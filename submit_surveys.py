from __future__ import annotations

import argparse
import ctypes
import json
import random
import re
import sys
from concurrent.futures import ThreadPoolExecutor, as_completed
from collections import Counter
from datetime import date, datetime, timedelta
from pathlib import Path
from threading import Lock
from urllib.parse import urlparse

from playwright.sync_api import TimeoutError as PlaywrightTimeout
from playwright.sync_api import sync_playwright


SURVEY_URL = "https://www.mcdolistens.com/surveygma"
ORDER_NUMBER_PAGE_TIMEOUT_MS = 170_000
QUESTION_READY_TIMEOUT_MS = 50_000
THANK_YOU_PAGE_TIMEOUT_MS = 90_000
GENDER_LABELS = {
    "male": "Male",
    "female": "Female",
    "non-binary": "Non-binary",
    "genderqueer": "Genderqueer",
    "transgender female": "Transgender Female",
    "transgender male": "Transgender Male",
    "others": "Others",
    "i choose not to identify": "I choose not to identify",
}
ORDER_TYPE_LABELS = {
    "dine_in": "Dine-in",
    "take_away": "Take Away",
    "drive_thru": "Drive Thru",
    "delivery_home": "Delivery to my home by J&T delivery service",
    "delivery_office": "Delivery to my office by J&T delivery service",
}
RECEIVED_ORDER_LABELS = {
    "front_counter": "Front Counter",
    "mccafe": "McCafe",
    "curbside": "Curbside",
    "table_service": "Table Service",
    "dessert_kiosk": "Dessert Kiosk",
}
RATING_MARKERS = {
    "overall satisfaction": "overall",
    "speed of service": "speed",
    "friendliness of the crew": "friendliness",
    "cleanliness of the restaurant": "cleanliness",
    "quality of food and drink": "food_quality",
    "taste of your food": "food_taste",
    "how valued did you feel": "valued",
}


class SurveyFlowError(RuntimeError):
    pass


def normalize(text: str) -> str:
    return " ".join(text.split()).casefold()


def validate_record(row: object, index: int) -> dict:
    prefix = f"Record {index}"
    if not isinstance(row, dict):
        raise ValueError(f"{prefix} must be a JSON object.")

    if row.get("consent") is not True:
        raise ValueError(f"{prefix}: set consent=true only after the respondent agrees to the survey terms.")

    age = row.get("age")
    if not isinstance(age, int) or isinstance(age, bool) or not 12 <= age <= 120:
        raise ValueError(f"{prefix}: age must be an integer from 12 to 120.")
    if age < 18 and row.get("guardian_consent") is not True:
        raise ValueError(f"{prefix}: respondents under 18 need recorded parent/guardian consent.")

    for field in ("survey_code", "order_number"):
        value = row.get(field)
        if not isinstance(value, str) or not re.fullmatch(r"\d+", value):
            raise ValueError(f"{prefix}: {field} must be the exact digits from the receipt, stored as a string.")

    try:
        visit_date = date.fromisoformat(row.get("visit_date", ""))
    except (TypeError, ValueError):
        raise ValueError(f"{prefix}: visit_date must use YYYY-MM-DD.") from None
    today = datetime.now().astimezone().date()
    if visit_date > today or visit_date < today - timedelta(days=3):
        raise ValueError(f"{prefix}: visit_date must be today or within the previous three days.")

    try:
        datetime.strptime(row.get("order_time", ""), "%H:%M")
    except (TypeError, ValueError):
        raise ValueError(f"{prefix}: order_time must use 24-hour HH:MM format.") from None

    if row.get("order_type") not in ORDER_TYPE_LABELS:
        raise ValueError(f"{prefix}: order_type is not a supported receipt option.")
    if row.get("received_order") not in RECEIVED_ORDER_LABELS:
        raise ValueError(f"{prefix}: received_order is not a supported survey option.")

    companions = row.get("companions")
    if companions not in ("alone", "group"):
        raise ValueError(f"{prefix}: companions must be 'alone' or 'group'.")
    group_size = row.get("group_size")
    if companions == "group" and (not isinstance(group_size, int) or isinstance(group_size, bool) or not 2 <= group_size <= 10):
        raise ValueError(f"{prefix}: group_size must match the respondent's answer and be from 2 to 10.")

    ratings = row.get("ratings")
    rating_keys = ("overall", "speed", "friendliness", "cleanliness", "food_quality", "food_taste", "valued")
    if not isinstance(ratings, dict):
        raise ValueError(f"{prefix}: ratings must be an object.")
    for key in rating_keys:
        value = ratings.get(key)
        if not isinstance(value, int) or isinstance(value, bool) or not 1 <= value <= 5:
            raise ValueError(f"{prefix}: ratings.{key} must be the customer's dump score from 1 to 5.")

    for field in ("order_accurate", "problems"):
        if not isinstance(row.get(field), bool):
            raise ValueError(f"{prefix}: {field} must be true or false from the customer's answer.")
    if row["problems"] and not str(row.get("problem_details", "")).strip():
        raise ValueError(f"{prefix}: problem_details is required when problems=true.")

    recommendation = row.get("recommendation")
    if not isinstance(recommendation, int) or isinstance(recommendation, bool) or not 1 <= recommendation <= 10:
        raise ValueError(f"{prefix}: recommendation must be the customer's dump score from 1 to 10.")

    comment = row.get("comment")
    if not isinstance(comment, str) or len(comment) > 4000:
        raise ValueError(f"{prefix}: comment must be a string of at most 4000 characters.")

    if row.get("mailing_list") != "skip":
        raise ValueError(f"{prefix}: this helper supports the recorded mailing_list='skip' choice only.")

    gender = row.get("gender")
    if not isinstance(gender, str) or gender.casefold() not in GENDER_LABELS:
        raise ValueError(f"{prefix}: gender must match a survey choice reported by the respondent.")

    return row


def load_records(path: Path) -> list[dict]:
    try:
        data = json.loads(path.read_text(encoding="utf-8-sig"))
    except FileNotFoundError:
        raise ValueError(f"Input file not found: {path}") from None
    except json.JSONDecodeError as exc:
        raise ValueError(f"Input file is not valid JSON (line {exc.lineno}).") from None

    if not isinstance(data, list) or not data:
        raise ValueError("Input must be a non-empty JSON array, with one object per dump receipt.")
    records = [validate_record(row, i + 1) for i, row in enumerate(data)]
    keys = [(r["survey_code"], r["order_number"], r["visit_date"], r["order_time"]) for r in records]
    if len(keys) != len(set(keys)):
        raise ValueError("Duplicate receipt/order/date/time tuple found; duplicate rows were not submitted.")
    return records


def visible_question_title(page) -> str:
    titles = page.locator(".msections:visible .QuestionTitle")
    if titles.count():
        return " ".join(titles.first.inner_text().split())
    return ""


def visible_input_metadata(page) -> list[dict[str, str]]:
    """Describe visible controls for diagnostics without reading their values."""
    return page.locator("input:visible, textarea:visible, select:visible").evaluate_all(
        """elements => elements.map(e => ({
            tag: e.tagName.toLowerCase(),
            id: e.id || '',
            name: e.getAttribute('name') || '',
            type: e.getAttribute('type') || '',
            placeholder: e.getAttribute('placeholder') || '',
            aria_label: e.getAttribute('aria-label') || '',
            labels: e.labels ? [...e.labels].map(x => x.innerText.trim()).filter(Boolean).join(' ') : ''
        }))"""
    )


def click_next(page) -> None:
    next_button = page.get_by_role("button", name="Next")
    for i in range(next_button.count()):
        if next_button.nth(i).is_visible():
            next_button.nth(i).click()
            return
    next_link = page.locator("a:visible").filter(has_text=re.compile(r"^\s*Next\s*$"))
    if next_link.count():
        next_link.first.click()
        return
    raise SurveyFlowError("A visible Next control was not found.")


def wait_for_next_question(page, old_title: str) -> str:
    try:
        page.wait_for_function(
            """old => {
                const visible = e => !!e && !!(e.offsetWidth || e.offsetHeight || e.getClientRects().length);
                const title = [...document.querySelectorAll('.msections .QuestionTitle')].find(visible);
                const text = title ? title.innerText.trim() : '';
                if (!title || !text || text === old) return false;
                const section = title.closest('.msections');
                if (!section) return false;
                const selector = 'input:not([type=hidden]), textarea, select, button, a[role=button], label, .skip-btn, .rating-option, .num-option, .like-btn, .dislike-btn, [role=radio], [role=slider]';
                return [...section.querySelectorAll(selector)].some(visible);
            }""",
            arg=old_title,
            timeout=QUESTION_READY_TIMEOUT_MS,
        )
    except PlaywrightTimeout:
        raise SurveyFlowError("The next survey question and its answer controls did not become visible.") from None
    title = visible_question_title(page)
    print(f"[wait] Next question controls are ready: {title}", flush=True)
    return title


def click_next_and_wait(page, old_title: str) -> str:
    click_next(page)
    return wait_for_next_question(page, old_title)


def select_labeled_control(label) -> None:
    control = label.locator("input[type=radio], input[type=checkbox]")
    if control.count():
        control.evaluate(
            """e => {
                e.checked = true;
                e.dispatchEvent(new Event('input', {bubbles: true}));
                e.dispatchEvent(new Event('change', {bubbles: true}));
            }"""
        )
        if not control.is_checked():
            raise SurveyFlowError("The requested radio/checkbox did not retain its selected state.")
    else:
        label.locator(".cr").click()


def choose_label(page, wanted: str):
    target = normalize(wanted)
    labels = page.locator(".msections:visible label")
    for i in range(labels.count()):
        label = labels.nth(i)
        if normalize(label.inner_text()) == target and label.is_visible():
            select_labeled_control(label)
            return label
    raise SurveyFlowError("The requested answer label is not present on the current page.")


def choose_receipt_date(page, date_text: str) -> None:
    target = date.fromisoformat(date_text)
    today = datetime.now().astimezone().date()
    month_delta = (target.year - today.year) * 12 + target.month - today.month
    if month_delta not in (0, -1):
        raise SurveyFlowError("The date picker is outside the tested current/previous-month range.")

    field = page.locator("#txtdateofvisit")
    field.wait_for(state="visible", timeout=20000)
    # Keep the datepicker's internal selection and the native input value in sync.
    field.evaluate(
        """(e, value) => {
            const $ = window.jQuery;
            if (!$ || typeof $.fn.datepicker !== 'function') {
                throw new Error('The page datepicker API is unavailable.');
            }
            $(e).datepicker('update', value);
        }""",
        date_text,
    )
    try:
        page.wait_for_function(
            """expected => {
                const e = document.querySelector('#txtdateofvisit');
                const $ = window.jQuery;
                if (!e || !e.value || !$ || typeof $.fn.datepicker !== 'function') return false;
                return e.value === expected && $(e).datepicker('getDates').length === 1;
            }""",
            arg=date_text,
            timeout=5000,
        )
    except PlaywrightTimeout:
        raise SurveyFlowError("The datepicker did not retain the receipt date in its selected state.") from None
    field.evaluate("e => e.blur()")
    try:
        page.wait_for_function(
            """expected => {
                const e = document.querySelector('#txtdateofvisit');
                const $ = window.jQuery;
                return !!e && e.value === expected && !!$ && $(e).datepicker('getDates').length === 1;
            }""",
            arg=date_text,
            timeout=5000,
        )
    except PlaywrightTimeout:
        raise SurveyFlowError("The receipt date was cleared when the date control lost focus.") from None


def fill_receipt(page, row: dict) -> None:
    print("[page] Opening survey and checking for a return-later message.", flush=True)
    page.goto(SURVEY_URL, wait_until="domcontentloaded", timeout=60000)
    page.wait_for_load_state("networkidle", timeout=60000)
    body = normalize(page.locator("body").inner_text())
    if "please come back tomorrow" in body:
        raise SurveyFlowError("The site asked the respondent to return later; stopping without changing browser state.")

    print("[page] Recording the respondent's consent choice.", flush=True)
    consent = page.locator(".msections:visible label").filter(has_text="I agree with the terms and conditions.").first
    consent.locator(".cr").click()
    if not page.locator("#tcagreed").is_checked():
        raise SurveyFlowError("The recorded consent choice did not select on the welcome page.")
    page.locator("#btnDisabled_tc").click()
    print("[page] Receipt instructions.", flush=True)
    page.get_by_text("To begin, we will be asking you to provide certain details from your receipt.", exact=False).wait_for(state="visible", timeout=20000)
    click_next(page)

    print("[page] Entering the receipt survey code.", flush=True)
    survey_code_input = page.locator("#txtrestaurantnumber")
    survey_code_input.wait_for(state="visible", timeout=20000)
    survey_code_input.fill(row["survey_code"])
    if survey_code_input.input_value() != row["survey_code"]:
        raise SurveyFlowError("The survey-code field did not retain its input; no survey response was submitted.")
    print("[page] Survey-code field received the record value; waiting up to 90 seconds for the Order Number page.", flush=True)
    click_next(page)

    try:
        page.locator("#txtordernumber").wait_for(state="visible", timeout=ORDER_NUMBER_PAGE_TIMEOUT_MS)
    except PlaywrightTimeout:
        controls = visible_input_metadata(page)
        print(
            "[inspect] Visible form controls (values omitted): "
            + json.dumps(controls, ensure_ascii=False),
            flush=True,
        )
        body = normalize(page.locator("body").inner_text())
        if any(word in body for word in ("invalid", "incorrect", "not recognized", "check your receipt")):
            reason = "the site displayed a validation message after survey-code entry"
        elif any(item.get("id") == "txtrestaurantnumber" for item in controls):
            reason = "the site remained on the Survey Code page"
        else:
            reason = "the expected Order Number page did not appear"
        raise SurveyFlowError(f"Survey-code step stopped: {reason}; no response was submitted.") from None
    print("[wait] Order Number page controls are ready.", flush=True)

    print("[page] Entering the receipt order number.", flush=True)
    order_number_input = page.locator("#txtordernumber")
    order_number_input.fill(row["order_number"])
    if order_number_input.input_value() != row["order_number"]:
        raise SurveyFlowError("The order-number field did not retain its input; no survey response was submitted.")
    print("[page] Order-number field received the record value; waiting for site validation.", flush=True)
    click_next(page)

    try:
        page.locator("#txtdateofvisit").wait_for(state="visible", timeout=20000)
    except PlaywrightTimeout:
        body = normalize(page.locator("body").inner_text())
        if "already" in body and any(word in body for word in ("used", "completed", "participated")):
            reason = "the site indicated the receipt was already used"
        elif any(word in body for word in ("invalid", "incorrect", "check your receipt", "not recognized")):
            reason = "the site showed a receipt-validation message"
        else:
            reason = "the expected date/time page did not appear"
        raise SurveyFlowError(f"Receipt step stopped: {reason}; no response was submitted.") from None
    print("[wait] Receipt date/time controls are ready.", flush=True)

    print("[page] Selecting receipt date and time.", flush=True)
    choose_receipt_date(page, row["visit_date"])
    time_field = page.locator("#txttime")
    time_field.wait_for(state="visible", timeout=QUESTION_READY_TIMEOUT_MS)
    time_field.fill(row["order_time"])
    time_field.dispatch_event("input")
    time_field.dispatch_event("change")
    time_field.evaluate("e => e.blur()")
    if time_field.input_value() != row["order_time"]:
        raise SurveyFlowError("The time selector did not retain the receipt time.")
    click_next(page)

    print("[page] Selecting order type.", flush=True)
    order_label = ORDER_TYPE_LABELS[row["order_type"]]
    label = page.locator(".msections:visible label").filter(has_text=order_label).first
    label.wait_for(state="visible", timeout=20000)
    print("[wait] Order type controls are ready.", flush=True)
    choose_label(page, order_label)
    handoff_label = page.locator(".msections:visible label").filter(
        has_text=RECEIVED_ORDER_LABELS[row["received_order"]]
    ).first
    handoff_label.wait_for(state="visible", timeout=QUESTION_READY_TIMEOUT_MS)
    print("[wait] Order handoff controls are ready.", flush=True)


def handle_questionnaire(
    page,
    row: dict,
    stop_before_submit: bool,
    completion_screenshot_path: Path = Path("survey-completion.png"),
) -> bool:
    for _ in range(30):
        body = normalize(page.locator("body").inner_text())
        if "your feedback matters to us" in body and "thank you for participating" in body:
            return True

        title = visible_question_title(page)
        q = normalize(title)

        if "please tell us how did you receive your order" in q or "how did you receive your order on this visit" in q:
            print("[page] Order handoff question.", flush=True)
            choose_label(page, RECEIVED_ORDER_LABELS[row["received_order"]])
            wait_for_next_question(page, title)
        elif "were you alone on this visit" in q or "alone on this visit" in q:
            print("[page] Companions question.", flush=True)
            if row["companions"] == "alone":
                choose_label(page, "I was alone")
                wait_for_next_question(page, title)
            else:
                labels = page.locator(".msections:visible label")
                group_label = None
                for i in range(labels.count()):
                    candidate = labels.nth(i)
                    if normalize(candidate.inner_text()).startswith("we were"):
                        group_label = candidate
                        break
                if group_label is None:
                    raise SurveyFlowError("Group-size choice is not present on the companions page.")
                select_labeled_control(group_label)
                group_input = page.locator(".msections:visible input[type=number]").first
                group_input.wait_for(state="visible", timeout=QUESTION_READY_TIMEOUT_MS)
                group_input.fill(str(row["group_size"]))
                click_next_and_wait(page, title)
        elif any(marker in q for marker in RATING_MARKERS):
            key = next(key for marker, key in RATING_MARKERS.items() if marker in q)
            print(f"[page] Satisfaction question: {key}.", flush=True)
            old = title
            value = row["ratings"][key]
            option = page.locator(f".msections:visible li.rating-option[data-rating='{value}']")
            option.evaluate("e => e.click()")
            if "mactiverating" not in (option.get_attribute("class") or ""):
                raise SurveyFlowError(f"The satisfaction rating '{key}' did not become selected.")
            click_next_and_wait(page, old)
        elif "was your order accurate" in q:
            print("[page] Order accuracy question.", flush=True)
            old = title
            selector = ".msections:visible .like-btn.rating-option" if row["order_accurate"] else ".msections:visible .dislike-btn.rating-option"
            option = page.locator(selector)
            option.evaluate("e => e.click()")
            if "mactiverating" not in (option.get_attribute("class") or ""):
                raise SurveyFlowError("The order-accuracy choice did not become selected.")
            click_next_and_wait(page, old)
        elif "did you experience any problems today" in q:
            print("[page] Problems question.", flush=True)
            old = title
            choose_label(page, "Yes" if row["problems"] else "No")
            wait_for_next_question(page, old)
        elif row["problems"] and ("problem" in q or "what happened" in q):
            print("[page] Problem details question.", flush=True)
            details = page.locator(".msections:visible textarea")
            if not details.count():
                raise SurveyFlowError("The site requested a problem follow-up control that is not mapped.")
            old = title
            details.first.fill(row["problem_details"])
            click_next_and_wait(page, old)
        elif "how likely would you be to recommend" in q:
            print("[page] Recommendation scale.", flush=True)
            old = title
            value = row["recommendation"]
            option = page.locator(f".msections:visible .numeric-list li.num-option[data-index='{value}']")
            option.evaluate("e => e.click()")
            if option.get_attribute("aria-checked") != "true":
                raise SurveyFlowError("The recommendation score did not become selected.")
            click_next_and_wait(page, old)
        elif "delight you today" in q or "what could we have done better" in q:
            print("[page] Customer comment page.", flush=True)
            textareas = page.locator(".msections:visible textarea")
            if not textareas.count():
                raise SurveyFlowError("The comment text area is missing on the open-comment page.")
            old = title
            textareas.first.fill(row["comment"])
            click_next_and_wait(page, old)
        elif "please provide your details to be part of our mailing list" in q:
            print("[page] Mailing-list choice.", flush=True)
            skip = page.locator(".msections:visible .skip-btn")
            skip.wait_for(state="visible", timeout=15000)
            skip.evaluate("e => e.click()")
            page.locator(".msections:visible #ddl_8112").wait_for(
                state="visible", timeout=QUESTION_READY_TIMEOUT_MS
            )
            print("[wait] Demographic controls are ready.", flush=True)
        elif page.locator(".msections:visible #ddl_8112").count():
            print("[page] Demographics page.", flush=True)
            gender = GENDER_LABELS[row["gender"].casefold()]
            page.locator(".msections:visible #ddl_8112").select_option(label=gender)
            page.locator(".msections:visible #txtothers").fill(str(row["age"]))
            if stop_before_submit:
                print("[page] Stopping before the final submit action.", flush=True)
                return False
            print("[submit] Sending the completed response through the site page.", flush=True)
            click_next(page)
            page.wait_for_function(
                """expected => [...document.querySelectorAll('body *')].some(e => {
                    const style = getComputedStyle(e);
                    return e.textContent.trim() === expected && e.getClientRects().length > 0 &&
                        style.display !== 'none' && style.visibility !== 'hidden';
                })""",
                arg="Your feedback matters to us!",
                timeout=THANK_YOU_PAGE_TIMEOUT_MS,
            )
            print("[submit] Thank-you confirmation received.", flush=True)
            page.screenshot(path=str(completion_screenshot_path), full_page=True)
            print(f"[inspect] Thank-you screenshot saved to {completion_screenshot_path}.", flush=True)
            return True
        else:
            raise SurveyFlowError("An unrecognized question or control appeared; the record was not advanced.")

    raise SurveyFlowError("Stopped after 30 screens without reaching the final page.")


def write_traffic_summary(path: Path, events: list[dict]) -> None:
    counts = Counter((e["kind"], e["method"], e["host"], e["type"], e.get("status")) for e in events)
    lines = [
        "App Listens request summary",
        f"Captured: {datetime.now().astimezone().date().isoformat()}",
        "Stored fields: method, hostname, resource type, response status only.",
        "Not stored: URL paths, query strings, cookies, request/response bodies, receipt identifiers, answers, or personal data.",
        "",
    ]
    for (kind, method, host, resource_type, status), count in sorted(counts.items()):
        suffix = f" status={status}" if status is not None else ""
        lines.append(f"{kind} {method} {host} {resource_type}{suffix}: {count}")
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def run(
    input_path: Path,
    audit_path: Path,
    stop_before_submit: bool,
    headed: bool = False,
    stop_after_receipt: bool = False,
) -> int:
    records = load_records(input_path)
    if stop_before_submit and len(records) != 1:
        raise ValueError("--stop-before-submit is intended for exactly one record.")
    if stop_after_receipt and len(records) != 1:
        raise ValueError("--stop-after-receipt is intended for exactly one record.")
    if stop_before_submit and stop_after_receipt:
        raise ValueError("Choose either --stop-before-submit or --stop-after-receipt.")
    traffic: list[dict] = []

    with sync_playwright() as p:
        browser = p.chromium.launch(
            channel="msedge",
            headless=not headed,
            args=["--inprivate"] if headed else [],
        )
        context = browser.new_context(viewport={"width": 1028, "height": 706}, device_scale_factor=1.25)
        page = context.new_page()
        page.on("request", lambda req: traffic.append({"kind": "request", "method": req.method, "host": urlparse(req.url).hostname or "", "type": req.resource_type}))
        page.on("response", lambda res: traffic.append({"kind": "response", "method": res.request.method, "host": urlparse(res.url).hostname or "", "type": res.request.resource_type, "status": res.status}))

        completed = 0
        active_index = 0
        try:
            for index, row in enumerate(records, start=1):
                active_index = index
                print(f"Record {index}/{len(records)}: opening the receipt flow.")
                fill_receipt(page, row)
                if stop_after_receipt:
                    status = "receipt_flow_confirmed_questionnaire_not_started"
                    with audit_path.open("a", encoding="utf-8") as audit:
                        audit.write(f"{datetime.now().astimezone().isoformat(timespec='seconds')} record={index} status={status}\n")
                    print("[done] Receipt flow reached the order-type page; questionnaire was not started.", flush=True)
                    break
                submitted = handle_questionnaire(page, row, stop_before_submit)
                if submitted:
                    body = normalize(page.locator("body").inner_text())
                    if "your feedback matters to us" not in body or "thank you for participating" not in body:
                        raise SurveyFlowError("The expected thank-you screen was not reached.")
                    completed += 1
                    status = "thank_you_confirmed"
                    print(f"Record {index}/{len(records)}: thank-you screen confirmed.")
                else:
                    status = "prepared_before_final_submit"
                    print("Stopped at the final demographics page; no final submission was made.")
                with audit_path.open("a", encoding="utf-8") as audit:
                    audit.write(f"{datetime.now().astimezone().isoformat(timespec='seconds')} record={index} status={status}\n")
                if not submitted:
                    break
                if index < len(records):
                    page.goto(SURVEY_URL, wait_until="domcontentloaded", timeout=60000)
                    page.wait_for_load_state("networkidle", timeout=60000)
                    body = normalize(page.locator("body").inner_text())
                    if "please come back tomorrow" in body:
                        raise SurveyFlowError("The site asked the respondent to return later; remaining records were left untouched.")
                    page.locator("#tcagreed").wait_for(state="visible", timeout=60000)
        except Exception as exc:
            write_traffic_summary(Path("survey-traffic-summary.txt"), traffic)
            if headed:
                try:
                    failure_image = Path("survey-failure.png")
                    page.screenshot(path=str(failure_image), full_page=True)
                    print(f"[inspect] Failure screenshot saved to {failure_image}.", flush=True)
                except Exception:
                    print("[inspect] Could not capture a failure screenshot.", flush=True)
            if isinstance(exc, SurveyFlowError):
                safe_detail = re.sub(r"[\r\n]+", " ", str(exc))
                print(f"Stopped safely: {safe_detail}")
            elif isinstance(exc, ValueError):
                safe_detail = re.sub(r"[\r\n]+", " ", str(exc))
                print(f"Stopped safely: {safe_detail}")
            else:
                safe_detail = "browser_or_site_error_details_redacted"
                print("Stopped safely after a browser/site error. Details are omitted to protect receipt and customer data.")
            if active_index:
                with audit_path.open("a", encoding="utf-8") as audit:
                    audit.write(
                        f"{datetime.now().astimezone().isoformat(timespec='seconds')} "
                        f"record={active_index} status=stopped_safely reason={safe_detail}\n"
                    )
            print(f"Completed {completed} of {len(records)} records.")
            if headed:
                try:
                    input("The InPrivate window is left open for review. Press Enter to close it...")
                except EOFError:
                    pass
            context.close()
            browser.close()
            return 1

        write_traffic_summary(Path("survey-traffic-summary.txt"), traffic)
        if stop_after_receipt:
            print("Receipt check finished; no customer answers were entered or submitted.")
        elif stop_before_submit:
            print("The final page is prepared for review; it was not submitted.")
        else:
            print(f"Finished: {completed} record(s) reached the thank-you screen.")
        if headed:
            try:
                input("Press Enter to close the InPrivate window...")
            except EOFError:
                pass
        context.close()
        browser.close()
    return 0


def load_comment_pool(path: Path) -> list[str]:
    try:
        comments = json.loads(path.read_text(encoding="utf-8-sig"))
    except FileNotFoundError:
        raise ValueError(f"Comment pool not found: {path}") from None
    except json.JSONDecodeError as exc:
        raise ValueError(f"Comment pool is not valid JSON (line {exc.lineno}).") from None
    if not isinstance(comments, list):
        raise ValueError("The comment pool must be a JSON array of strings.")
    pool = [comment.strip() for comment in comments if isinstance(comment, str) and comment.strip()]
    if not pool:
        raise ValueError("The comment pool contains no usable comments.")
    return pool


def generate_batch_records(
    order_start: int,
    order_end: int,
    survey_code: str,
    visit_date_text: str,
    start_time_text: str,
    rating: int,
    recommendation: int,
    comment_pool: list[str],
) -> list[dict]:
    if order_start < 0 or order_end < order_start:
        raise ValueError("Order range must be non-negative and the end must be at least the start.")
    if not re.fullmatch(r"\d+", survey_code):
        raise ValueError("Survey code must contain digits only.")
    if not 1 <= rating <= 5:
        raise ValueError("The shared rating must be from 1 to 5.")
    if not 1 <= recommendation <= 10:
        raise ValueError("The shared recommendation score must be from 1 to 10.")
    try:
        visit_date = date.fromisoformat(visit_date_text)
        first_time = datetime.strptime(start_time_text, "%H:%M").time()
    except ValueError:
        raise ValueError("Enter the visit date as YYYY-MM-DD and the first time as HH:MM (24-hour clock).") from None

    current_time = datetime.combine(visit_date, first_time)
    descending_records: list[dict] = []
    for order_number in range(order_end, order_start - 1, -1):
        record = {
            "consent": True,
            "guardian_consent": False,
            "survey_code": survey_code,
            "order_number": str(order_number),
            "visit_date": current_time.date().isoformat(),
            "order_time": current_time.strftime("%H:%M"),
            "order_type": random.choice(("dine_in", "take_away")),
            "received_order": random.choice(("front_counter", "curbside", "table_service")),
            "companions": "alone",
            "group_size": None,
            "ratings": {rating_key: rating for rating_key in RATING_MARKERS.values()},
            "order_accurate": True,
            "problems": False,
            "problem_details": "",
            "recommendation": recommendation,
            "comment": random.choice(comment_pool),
            "mailing_list": "skip",
            "gender": random.choice(("male", "female")),
            "age": random.randint(19, 49),
            "synthetic_test_data": True,
        }
        try:
            descending_records.append(validate_record(record, len(descending_records) + 1))
        except ValueError as exc:
            if "visit_date must be today or within the previous three days" in str(exc):
                raise ValueError(
                    f"{exc} Set a later date/time for the highest order number or reduce the range so all generated rows fit the allowed date window."
                ) from None
            raise
        current_time -= timedelta(minutes=random.randint(4, 9))
    return list(reversed(descending_records))


def parallel_error_result(index: int, exc: Exception, page, headed: bool, order_suffix: str, traffic: list[dict]) -> dict:
    if isinstance(exc, (SurveyFlowError, ValueError)):
        safe_detail = re.sub(r"[\r\n]+", " ", str(exc))
    else:
        safe_detail = "browser_or_site_error_details_redacted"
    if headed and page is not None:
        try:
            page.screenshot(path=f"survey-failure-{order_suffix}.png", full_page=True)
        except Exception:
            pass
    print(f"Record {index}: stopped safely: {safe_detail}", flush=True)
    return {
        "index": index,
        "status": "stopped_safely",
        "detail": safe_detail,
        "abort_remaining": "return later" in safe_detail.casefold() or "come back tomorrow" in safe_detail.casefold(),
        "traffic": traffic,
    }


def available_desktop_area() -> tuple[int, int, int, int]:
    if sys.platform == "win32":
        try:
            from ctypes import wintypes

            class Rect(ctypes.Structure):
                _fields_ = (("left", wintypes.LONG), ("top", wintypes.LONG), ("right", wintypes.LONG), ("bottom", wintypes.LONG))

            area = Rect()
            if ctypes.windll.user32.SystemParametersInfoW(0x0030, 0, ctypes.byref(area), 0):
                return area.left, area.top, area.right - area.left, area.bottom - area.top
        except Exception:
            pass
    return 0, 0, 1920, 1080


def window_tile(slot: int, total: int) -> tuple[int, int, int, int]:
    left, top, screen_width, screen_height = available_desktop_area()
    if total <= 5:
        row, column, columns = 0, slot, total
        row_top, row_height = top, screen_height
    else:
        first_row_count = (total + 1) // 2
        if slot < first_row_count:
            row, column, columns = 0, slot, first_row_count
        else:
            row, column, columns = 1, slot - first_row_count, total - first_row_count
        half_height = screen_height // 2
        row_top = top if row == 0 else top + half_height
        row_height = half_height if row == 0 else screen_height - half_height

    x1 = left + (column * screen_width) // columns
    x2 = left + ((column + 1) * screen_width) // columns
    return x1, row_top, x2 - x1, row_height


def set_browser_window_bounds(browser, x: int, y: int, width: int, height: int) -> None:
    session = None
    try:
        session = browser.new_browser_cdp_session()
        targets = session.send("Target.getTargets").get("targetInfos", [])
        page_target = next((target for target in targets if target.get("type") == "page"), None)
        if page_target is None:
            raise RuntimeError("No page target is available for window placement.")
        window = session.send("Browser.getWindowForTarget", {"targetId": page_target["targetId"]})
        session.send(
            "Browser.setWindowBounds",
            {
                "windowId": window["windowId"],
                "bounds": {"left": x, "top": y, "width": width, "height": height, "windowState": "normal"},
            },
        )
    except Exception as exc:
        print(f"[ui] Could not apply exact window bounds ({type(exc).__name__}); continuing with launch geometry.", flush=True)
    finally:
        if session is not None:
            try:
                session.detach()
            except Exception:
                pass


def run_parallel_record(
    index: int,
    row: dict,
    headed: bool,
    stop_before_submit: bool,
    stop_after_receipt: bool,
    slot: int,
    active_windows: int,
    completed_counter: list[int],
    completion_lock: Lock,
    total_records: int,
) -> dict:
    traffic: list[dict] = []
    page = None
    order_suffix = re.sub(r"\D", "", row.get("order_number", "")) or str(index)
    try:
        with sync_playwright() as p:
            browser = None
            context = None
            try:
                launch_args = ["--inprivate"] if headed else []
                viewport = {"width": 1028, "height": 706}
                if headed:
                    x, y, width, height = window_tile(slot, active_windows)
                    launch_args.extend(("--disable-translate", "--disable-features=TranslateUI", f"--window-position={x},{y}", f"--window-size={width},{height}"))
                    viewport = {"width": max(120, width - 16), "height": max(120, height - 96)}
                browser = p.chromium.launch(
                    channel="msedge",
                    headless=not headed,
                    args=launch_args,
                )
                context = browser.new_context(viewport=viewport, device_scale_factor=1.0 if headed else 1.25, locale="en-US")
                page = context.new_page()
                if headed:
                    set_browser_window_bounds(browser, x, y, width, height)
                page.on("request", lambda req: traffic.append({"kind": "request", "method": req.method, "host": urlparse(req.url).hostname or "", "type": req.resource_type}))
                page.on("response", lambda res: traffic.append({"kind": "response", "method": res.request.method, "host": urlparse(res.url).hostname or "", "type": res.request.resource_type, "status": res.status}))

                print(f"Record {index}: opening an independent browser.", flush=True)
                fill_receipt(page, row)
                if stop_after_receipt:
                    return {"index": index, "status": "receipt_flow_confirmed_questionnaire_not_started", "traffic": traffic}

                submitted = handle_questionnaire(
                    page,
                    row,
                    stop_before_submit,
                    Path(f"survey-completion-{order_suffix}.png"),
                )
                if not submitted:
                    return {"index": index, "status": "prepared_before_final_submit", "traffic": traffic}

                body = normalize(page.locator("body").inner_text())
                if "your feedback matters to us" not in body or "thank you for participating" not in body:
                    raise SurveyFlowError("The expected thank-you screen was not reached.")
                with completion_lock:
                    completed_counter[0] += 1
                    print(f"[progress] Final thank-you screen confirmed: {completed_counter[0]}/{total_records}.", flush=True)
                return {"index": index, "status": "thank_you_confirmed", "traffic": traffic}
            except Exception as exc:
                return parallel_error_result(index, exc, page, headed, order_suffix, traffic)
            finally:
                if context is not None:
                    try:
                        context.close()
                    except Exception:
                        pass
                if browser is not None:
                    try:
                        browser.close()
                    except Exception:
                        pass
    except Exception as exc:
        return parallel_error_result(index, exc, page, headed, order_suffix, traffic)


def run_parallel(
    input_path: Path,
    audit_path: Path,
    headed: bool = False,
    stop_before_submit: bool = False,
    stop_after_receipt: bool = False,
    workers: int = 10,
) -> int:
    if not 1 <= workers <= 10:
        raise ValueError("Parallel browser count must be between 1 and 10.")
    records = load_records(input_path)
    traffic: list[dict] = []
    completed_counter = [0]
    completion_lock = Lock()
    failed = 0
    halt_after_wave = False

    for wave_start in range(0, len(records), workers):
        wave = list(enumerate(records[wave_start:wave_start + workers], start=wave_start + 1))
        print(f"Starting batch {wave_start // workers + 1}: records {wave[0][0]}-{wave[-1][0]} of {len(records)}.", flush=True)
        if headed:
            print(f"[ui] Arranging {len(wave)} visible browsers across the desktop area.", flush=True)
        with ThreadPoolExecutor(max_workers=min(workers, len(wave))) as executor:
            futures = [
                executor.submit(
                    run_parallel_record,
                    index,
                    row,
                    headed,
                    stop_before_submit,
                    stop_after_receipt,
                    slot,
                    len(wave),
                    completed_counter,
                    completion_lock,
                    len(records),
                )
                for slot, (index, row) in enumerate(wave)
            ]
            results = []
            for future in as_completed(futures):
                result = future.result()
                results.append(result)

        for result in sorted(results, key=lambda item: item["index"]):
            status = result["status"]
            traffic.extend(result["traffic"])
            if status == "stopped_safely":
                failed += 1
            detail = result.get("detail", "")
            audit_line = (
                f"{datetime.now().astimezone().isoformat(timespec='seconds')} "
                f"record={result['index']} status={status}"
                f"{f' reason={detail}' if detail else ''}\n"
            )
            with audit_path.open("a", encoding="utf-8") as audit:
                audit.write(audit_line)
            print(f"Record {result['index']}/{len(records)}: {status}.", flush=True)
            if result.get("abort_remaining"):
                halt_after_wave = True

        if halt_after_wave:
            print("The site requested a return later; remaining batches were not started.", flush=True)
            break

    write_traffic_summary(Path("survey-traffic-summary.txt"), traffic)
    completed = completed_counter[0]
    print(f"Batch finished: {completed}/{len(records)} reached the final thank-you screen; {failed} stopped safely.")
    return 1 if failed else 0


def prompt_text(label: str, default: str | None = None) -> str:
    suffix = f" [{default}]" if default is not None else ""
    while True:
        try:
            value = input(f"{label}{suffix}: ").strip()
        except EOFError:
            if default is not None:
                return default
            raise ValueError(f"Missing required value for {label}.") from None
        if value:
            return value
        if default is not None:
            return default
        print("A value is required.")


def prompt_int(label: str, supplied: int | None, default: int | None = None) -> int:
    if supplied is not None:
        return supplied
    if not sys.stdin.isatty() and default is not None:
        return default
    while True:
        value = prompt_text(label, str(default) if default is not None else None)
        try:
            return int(value)
        except ValueError:
            print("Enter a whole number.")


def prompt_rating(supplied: int | None) -> int:
    if supplied is not None:
        if 1 <= supplied <= 5:
            return supplied
        raise ValueError("--rating must be from 1 to 5.")
    while True:
        rating = prompt_int("Rating for all seven rating items (1-5)", None)
        if 1 <= rating <= 5:
            return rating
        print("Enter a rating from 1 to 5.")


def prompt_recommendation(supplied: int | None) -> int:
    if supplied is not None:
        if 1 <= supplied <= 10:
            return supplied
        raise ValueError("--recommendation must be from 1 to 10.")
    while True:
        recommendation = prompt_int("Recommendation score (1-10)", None)
        if 1 <= recommendation <= 10:
            return recommendation
        print("Enter a recommendation score from 1 to 10.")


def choose_mode(supplied: str | None) -> str:
    if supplied:
        return supplied
    if not sys.stdin.isatty():
        return "single"
    print("Choose a run mode:\n  1) Single response\n  2) Batch generator and parallel browsers")
    while True:
        answer = prompt_text("Mode", "1").casefold()
        if answer in ("1", "single", "s"):
            return "single"
        if answer in ("2", "batch", "b"):
            return "batch"
        print("Choose 1 for single or 2 for batch.")


def prepare_batch(args: argparse.Namespace) -> tuple[Path, int]:
    order_start = prompt_int("First order number", args.order_start)
    order_end = prompt_int("Last order number", args.order_end)
    survey_code = args.survey_code or prompt_text("Survey code (digits only)")
    default_latest_order = datetime.now().astimezone() - timedelta(minutes=10)
    today = default_latest_order.date().isoformat()
    visit_date = args.visit_date or prompt_text("Date for highest order number (YYYY-MM-DD)", today)
    default_time = default_latest_order.strftime("%H:%M")
    start_time = args.start_time or prompt_text("Time for highest order number (24-hour HH:MM)", default_time)
    rating = prompt_rating(args.rating)
    recommendation = prompt_recommendation(args.recommendation)
    workers = prompt_int("Parallel browser count (maximum 10)", args.workers, 10)
    if not 1 <= workers <= 10:
        raise ValueError("Parallel browser count must be between 1 and 10.")
    output_path = args.output
    if output_path.resolve() == args.input.resolve():
        raise ValueError("Batch output must be a separate file so single-mode input is preserved.")
    if output_path.exists():
        if not sys.stdin.isatty() or prompt_text(f"Overwrite {output_path}? (y/N)", "N").casefold() not in ("y", "yes"):
            raise ValueError(f"Output already exists; choose another path with --output: {output_path}")

    comments = load_comment_pool(args.comments_pool)
    records = generate_batch_records(order_start, order_end, survey_code, visit_date, start_time, rating, recommendation, comments)
    output_path.parent.mkdir(parents=True, exist_ok=True)
    output_path.write_text(json.dumps(records, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"Generated {len(records)} synthetic records in {output_path}.", flush=True)
    print(f"Recommendation score {recommendation} will be used for every generated row.", flush=True)
    print("The highest order number gets this time; lower order numbers step backward by random 4-9 minute gaps.", flush=True)
    return output_path, workers


def main() -> int:
    parser = argparse.ArgumentParser(description="Enter a single saved response or generate a synthetic batch and process it with parallel browsers.")
    parser.add_argument("--mode", choices=("single", "batch"), help="Run the existing single mode or generate and run a batch")
    parser.add_argument("--input", type=Path, default=Path("survey-responses.json"), help="JSON array with one dump response per row")
    parser.add_argument("--output", type=Path, default=Path("survey-responses.batch.json"), help="Batch data dumper output; single-mode input is left unchanged")
    parser.add_argument("--comments-pool", type=Path, default=Path("review_comments_pool.json"), help="JSON string array used for generated comments")
    parser.add_argument("--order-start", type=int, help="First inclusive order number")
    parser.add_argument("--order-end", type=int, help="Last inclusive order number")
    parser.add_argument("--survey-code", help="Numeric survey code used by each generated row")
    parser.add_argument("--visit-date", help="Visit date for the highest order number (YYYY-MM-DD)")
    parser.add_argument("--start-time", "--latest-order-time", dest="start_time", help="Time for the highest order number (24-hour HH:MM)")
    parser.add_argument("--rating", type=int, help="Shared rating from 1 to 5 for all seven rating fields")
    parser.add_argument("--recommendation", type=int, help="Shared recommendation score from 1 to 10 for the batch")
    parser.add_argument("--workers", type=int, help="Parallel browser count, from 1 to 10 (default: 10)")
    parser.add_argument("--audit", type=Path, default=Path("survey-audit.txt"), help="PII-free completion log")
    parser.add_argument("--stop-before-submit", action="store_true", help="Do not click the final demographics Next control")
    parser.add_argument("--stop-after-receipt", action="store_true", help="Check receipt pages only; do not start the questionnaire")
    parser.add_argument("--headed", action="store_true", help="Show Edge InPrivate for inspection; default runs headless")
    parser.add_argument("--generate-only", action="store_true", help="Write the generated batch JSON without opening browsers")
    args = parser.parse_args()
    try:
        mode = choose_mode(args.mode)
        if mode == "batch":
            output_path, workers = prepare_batch(args)
            if args.generate_only:
                return 0
            return run_parallel(output_path, args.audit, args.headed, args.stop_before_submit, args.stop_after_receipt, workers)
        return run(args.input, args.audit, args.stop_before_submit, args.headed, args.stop_after_receipt)
    except ValueError as exc:
        print(f"Input validation failed: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())

