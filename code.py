# --- START OF FILE app.py (Extended) ---

from flask import Flask, request, jsonify, abort
from typing import Any, Dict, Optional, List, Tuple
import logging

# Standard library imports
import json
import ast
from datetime import datetime
from decimal import Decimal
from collections import defaultdict
import smtplib
from email.mime.multipart import MIMEMultipart
from email.mime.text import MIMEText
import mysql.connector

try:
    import mysql.connector
except ImportError:
    mysql = None
    logging.warning("mysql-connector-python not found. Database operations will fail.")

app = Flask(__name__)
logging.basicConfig(level=logging.INFO)

def validate_expense_input(employee_id: str, department: str, amount: str, purpose: str, currency: str) -> str:
    try:
        EMPLOYEES = {
            "E1001": {"name": "Amit Rao", "department": "SALES", "manager": "E2001", "active": True},
            "E1002": {"name": "Neha Sharma", "department": "MARKETING", "manager": "E2002", "active": True},
            "E1003": {"name": "Vikram Iyer", "department": "FINANCE", "manager": "E2003", "active": True},
            "E1004": {"name": "Priya Desai", "department": "HR", "manager": "E2004", "active": True},
            "E1005": {"name": "Rahul Jain", "department": "SALES", "manager": "E2001", "active": True},
            "E1006": {"name": "Kavita Sen", "department": "ENGINEERING", "manager": "E2005", "active": True},
            "E1007": {"name": "Suresh Patil", "department": "SUPPLY_CHAIN", "manager": "E2006", "active": True},
            "E1008": {"name": "Rina Gupta", "department": "LEGAL", "manager": "E2007", "active": True},
            "E1009": {"name": "Arjun Mehta", "department": "ENGINEERING", "manager": "E2005", "active": True},
            "E1010": {"name": "Maya Kapoor", "department": "MARKETING", "manager": "E2002", "active": True},
        }

        # Required fields
        required_fields = {
            "employee_id": employee_id,
            "department": department,
            "amount": amount,
            "purpose": purpose,
            "currency": currency
        }
        for field, value in required_fields.items():
            if value is None or str(value).strip() == "":
                return f"Failed_MissingOrEmptyField_{field}"

        emp_id = str(employee_id).strip()
        emp_record = EMPLOYEES.get(emp_id)
        if not emp_record:
            return "Failed_InvalidEmployeeID"

        # Amount numeric
        try:
            amt = float(amount)
            if amt <= 0:
                return "Failed_InvalidAmount_LessThanOrEqualToZero"
        except Exception:
            return "Failed_AmountNotNumeric"

        # Department match
        dept = str(department).strip().upper()
        if dept != emp_record["department"].strip().upper():
            return f"Failed_DeptMismatch_Input:{dept}_Expected:{emp_record['department']}"

        # Purpose
        purp = str(purpose).strip()
        if len(purp) < 3:
            return "Failed_PurposeTooShort"
        if len(purp) > 120:
            return "Failed_PurposeTooLong"

        # Currency code
        curr = str(currency).strip().upper()
        if len(curr) != 3 or not curr.isalpha():
            return "Failed_InvalidCurrencyCode"

        # make_safe helper: replace underscores & spaces with hyphens
        def make_safe(s: str) -> str:
            s = str(s).replace("_", "-").replace(" ", "-")
            while "--" in s:
                s = s.replace("--", "-")
            return s

        safe_purpose = make_safe(purp)
        safe_name = make_safe(emp_record["name"])
        safe_department = make_safe(emp_record["department"])
        safe_manager = emp_record["manager"]
        safe_active = str(emp_record["active"])

        result = (
            f"Passed_{emp_id}_{amt:.2f}_{safe_purpose}_{curr}_"
            f"{safe_name}_{safe_department}_{safe_manager}_{safe_active}"
        )
        return result

    except Exception as e:
        err = str(e).replace(" ", "-").replace("\n", "-")
        return f"Failed_Exception_{err}"

def policy_check(validated_payload: Any) -> str:
    try:
        # Accept either a direct string or a JSON wrapper {"validated_payload": "<string>"}
        if isinstance(validated_payload, dict) and "validated_payload" in validated_payload:
            s = str(validated_payload["validated_payload"]).strip()
        elif isinstance(validated_payload, str):
            s = validated_payload.strip()
        else:
            return "Failed_InvalidInput_NotAString"

        if not s:
            return "Failed_InvalidInput_EmptyString"

        # If validator already failed, pass it through
        if s.startswith("Failed_"):
            return s

        # Must begin with Passed_
        if not s.startswith("Passed_"):
            return "Failed_InvalidPrefix_ExpectedPassedOrFailed"

        # Limit splits to 8 so we get exactly 9 parts max
        parts = s.split("_", 8)
        if len(parts) < 9:
            return "Failed_InvalidPassedString_PartsMissing"

        _, employee_id, amount_str, purpose, currency, name, department, manager, active = parts

        try:
            amount = float(amount_str)
        except Exception:
            return f"Failed_InvalidAmountValue_{amount_str}"

        # Policy config
        approval_threshold = 5000.0  # INR
        high_proportion_ratio = 0.20  # 20%
        dept_budget_map = {
            "SALES": 100000.0,
            "ENGINEERING": 120000.0,
            "MARKETING": 90000.0,
            "FINANCE": 80000.0,
            "HR": 40000.0,
            "SUPPLY_CHAIN": 60000.0,
            "LEGAL": 30000.0,
        }

        dept_budget = dept_budget_map.get(department)
        
        # --- MODIFIED: Standardized output format for all successful checks ---
        # Format: {Decision}_{Reason}_{Approver}_{Amount}_{Currency}_{EmpID}_{Name}_{Dept}_{Manager}_{Active}_{Metadata}

        # 1) Department budget missing
        if dept_budget is None:
            return f"Escalate_DeptBudgetNotFound_FinanceController_{amount:.2f}_{currency}_{employee_id}_{name}_{department}_{manager}_{active}"

        # 2) Exceeds entire department budget -> CFO
        if amount > dept_budget:
            return f"Escalate_ExceedsDeptBudget_CFO_{amount:.2f}_{currency}_{employee_id}_{name}_{department}_{manager}_{active}_{dept_budget:.2f}"

        # 3) High proportion of monthly budget -> Finance Controller
        if amount > (high_proportion_ratio * dept_budget):
            pct = int(high_proportion_ratio * 100)
            return f"Escalate_Exceeds{pct}Percent_FinanceController_{amount:.2f}_{currency}_{employee_id}_{name}_{department}_{manager}_{active}_{dept_budget:.2f}"

        # 4) Exceeds approval threshold -> Manager
        if amount > approval_threshold:
            return f"Escalate_AmountExceedsThreshold_Manager_{amount:.2f}_{currency}_{employee_id}_{name}_{department}_{manager}_{active}_{approval_threshold:.2f}"

        # 5) Auto-approve
        return f"AutoApprove_WithinThreshold_System_{amount:.2f}_{currency}_{employee_id}_{name}_{department}_{manager}_{active}_{dept_budget:.2f}"

    except Exception as exc:
        err = str(exc).replace(" ", "-")
        return f"Failed_Exception_{err}"

# Configurable thresholds for anomaly detection
DUPLICATE_TIME_WINDOW_DAYS = 30
DUPLICATE_AMOUNT_REL_TOL = 0.01
FREQUENT_CLAIMS_WINDOW_DAYS = 7
FREQUENT_CLAIMS_THRESHOLD = 5
SAME_AMOUNT_REPEAT_THRESHOLD = 3
OVERSPEND_RATIO_ALERT = 0.9
OVERSPEND_RATIO_BLOCK = 1.0

# In-memory historical dataset
HISTORICAL_EXPENSES: List[Dict[str, Any]] = [
    {"employee_id":"E1001","department":"SALES","amount":5000,"purpose":"Client dinner","currency":"INR","timestamp":"2025-10-25T11:15:00"},
    {"employee_id":"E1002","department":"SALES","amount":1500,"purpose":"Taxi to client site","currency":"INR","timestamp":"2025-11-01T09:20:00"},
    {"employee_id":"E1001","department":"SALES","amount":5000,"purpose":"Client dinner","currency":"INR","timestamp":"2025-10-28T19:00:00"},
    {"employee_id":"E1003","department":"HR","amount":2000,"purpose":"Stationery purchase","currency":"INR","timestamp":"2025-09-15T14:32:00"},
    {"employee_id":"E1004","department":"FINANCE","amount":7500,"purpose":"Vendor lunch","currency":"INR","timestamp":"2025-10-02T13:10:00"},
    {"employee_id":"E1002","department":"SALES","amount":1500,"purpose":"Taxi to client site","currency":"INR","timestamp":"2025-10-22T08:50:00"},
    {"employee_id":"E1005","department":"SALES","amount":12000,"purpose":"Conference fee","currency":"INR","timestamp":"2025-09-30T10:00:00"},
    {"employee_id":"E1001","department":"SALES","amount":2500,"purpose":"Client gifts","currency":"INR","timestamp":"2025-11-03T15:45:00"},
    {"employee_id":"E1006","department":"IT","amount":45000,"purpose":"Server replacement","currency":"INR","timestamp":"2025-08-12T12:00:00"},
    {"employee_id":"E1007","department":"OPS","amount":3200,"purpose":"Courier charges","currency":"INR","timestamp":"2025-11-04T11:22:00"},
    {"employee_id":"E1001","department":"SALES","amount":4950,"purpose":"Client dinner","currency":"INR","timestamp":"2025-09-29T20:05:00"},
    {"employee_id":"E1008","department":"SALES","amount":5000,"purpose":"Client dinner","currency":"INR","timestamp":"2025-10-12T19:30:00"},
    {"employee_id":"E1009","department":"HR","amount":800,"purpose":"Recruitment advertising","currency":"INR","timestamp":"2025-10-18T10:15:00"},
    {"employee_id":"E1001","department":"SALES","amount":5000,"purpose":"Client dinner","currency":"INR","timestamp":"2025-10-26T19:10:00"},
    {"employee_id":"E1010","department":"SALES","amount":6000,"purpose":"Sales meeting","currency":"INR","timestamp":"2025-11-02T18:00:00"},
    {"employee_id":"E1001","department":"SALES","amount":4990,"purpose":"Client dinner","currency":"INR","timestamp":"2025-10-20T20:00:00"},
    {"employee_id":"E1011","department":"LEGAL","amount":2200,"purpose":"Notary fees","currency":"INR","timestamp":"2025-09-05T14:00:00"},
    {"employee_id":"E1002","department":"SALES","amount":3000,"purpose":"Client brunch","currency":"INR","timestamp":"2025-11-05T11:30:00"},
    {"employee_id":"E1012","department":"SALES","amount":5000,"purpose":"Client dinner","currency":"INR","timestamp":"2025-10-30T19:05:00"},
    {"employee_id":"E1001","department":"SALES","amount":500,"purpose":"Parking charges","currency":"INR","timestamp":"2025-11-06T08:00:00"},
    {"employee_id":"E1001","department":"SALES","amount":2500,"purpose":"Client gifts","currency":"INR","timestamp":"2025-10-02T15:00:00"},
    {"employee_id":"E1013","department":"SALES","amount":5000,"purpose":"Client dinner","currency":"INR","timestamp":"2025-09-18T20:20:00"},
    {"employee_id":"E1002","department":"SALES","amount":1500,"purpose":"Taxi to client site","currency":"INR","timestamp":"2025-11-06T09:00:00"},
    {"employee_id":"E1014","department":"FINANCE","amount":1200,"purpose":"Bank charges","currency":"INR","timestamp":"2025-10-11T10:00:00"},
    {"employee_id":"E1001","department":"SALES","amount":5000,"purpose":"Client dinner","currency":"INR","timestamp":"2025-09-10T20:00:00"},
    {"employee_id":"E1015","department":"OPS","amount":3200,"purpose":"Courier charges","currency":"INR","timestamp":"2025-11-07T11:22:00"},
    {"employee_id":"E1002","department":"SALES","amount":1500,"purpose":"Taxi to client site","currency":"INR","timestamp":"2025-10-15T08:55:00"},
    {"employee_id":"E1016","department":"SALES","amount":9000,"purpose":"Regional event","currency":"INR","timestamp":"2025-08-22T09:00:00"},
    {"employee_id":"E1017","department":"HR","amount":2000,"purpose":"Training lunch","currency":"INR","timestamp":"2025-10-21T13:30:00"},
    {"employee_id":"E1001","department":"SALES","amount":5000,"purpose":"Client dinner","currency":"INR","timestamp":"2025-08-30T19:30:00"}
]

# Anomaly detection helper functions
def parse_iso(dt_str: str) -> Optional[datetime]:
    try: return datetime.fromisoformat(dt_str)
    except Exception:
        try:
            if dt_str.endswith("Z"): return datetime.fromisoformat(dt_str.replace("Z", "+00:00"))
        except Exception: return None
    return None

def approx_equal(a: float, b: float, rel_tol: float) -> bool:
    if a == b: return True
    return abs(a - b) <= rel_tol * max(abs(a), abs(b), 1.0)

def anomaly_detection(input_string: str) -> Dict[str, Any]:
    try:
        # 1. Input Validation
        if not isinstance(input_string, str) or not input_string.strip():
            return {"error": "Input must be a non-empty string."}
        
        input_string = input_string.strip()
        if input_string.startswith("Failed_"):
            return {
                "decision": "Abort", 
                "reason": "Anomaly detection skipped due to prior failure.", 
                "details": input_string
            }

        # 2. Smart Parsing based on prefix
        parts = input_string.split('_')
        
        # Default values
        decision = "AutoApprove" # Assume this until anomalies or policy rules change it
        reason = "Initial"
        approver_level = "System"
        department_budget = None
        approval_threshold = 0.0

        if input_string.startswith("Passed_"):
            # Parsing the output from `validate_expense_input` (9 parts)
            if len(parts) < 9:
                return {"error": f"Invalid 'Passed_' string format. Expected 9 parts, got {len(parts)}."}
            _, employee_id, amount_str, _, currency, employee_name, department, manager_id, _ = parts
            amount = float(amount_str)
            reason = "FromValidator" # Set a specific reason

        elif input_string.startswith(("AutoApprove_", "Escalate_")):
            # Parsing the output from `policy_check` (10 or 11 parts)
            if len(parts) < 10:
                return {"error": f"Invalid policy string format. Expected at least 10 parts, got {len(parts)}."}
            
            decision, reason, approver_level, amount_str, currency, employee_id, employee_name, department, manager_id, _, *metadata_parts = parts
            amount = float(amount_str)

            # Extract optional metadata
            if metadata_parts:
                try:
                    metadata_val = float(metadata_parts[0])
                    if "Budget" in reason or "Percent" in reason or "WithinThreshold" in reason:
                        department_budget = metadata_val
                    elif "AmountExceedsThreshold" in reason:
                        approval_threshold = metadata_val
                except (ValueError, IndexError):
                    logging.warning(f"Could not parse metadata from policy string: {input_string}")
        else:
            return {"error": f"Unrecognized string format. Must start with 'Passed_', 'AutoApprove_', or 'Escalate_'."}

        # 3. Prepare data for anomaly checks
        expense_data = {
            "employee_id": employee_id,
            "employee_name": employee_name.replace('-', ' '),
            "department": department,
            "amount": amount,
            "currency": currency,
            "manager_id": manager_id
        }

        incoming_dt = datetime.utcnow()
        anomalies, duplicate_examples = [], []

        # --- Anomaly Checks (logic is unchanged, uses parsed variables) ---
        # 1) Duplicate detection
        for h in HISTORICAL_EXPENSES:
            if h.get("employee_id") != employee_id or h.get("currency") != currency: continue
            h_ts = parse_iso(h.get("timestamp", ""))
            if h_ts is None or not (0 <= (incoming_dt - h_ts).days <= DUPLICATE_TIME_WINDOW_DAYS): continue
            if not approx_equal(amount, float(h.get("amount", 0.0)), DUPLICATE_AMOUNT_REL_TOL): continue
            duplicate_examples.append(h)
        if duplicate_examples:
            anomalies.append({
                "type": "duplicate",
                "message": f"Found {len(duplicate_examples)} similar claims within {DUPLICATE_TIME_WINDOW_DAYS} days.",
                "examples": duplicate_examples[:5]
            })

        # 2) Department overspend projection
        projected_total = None
        # Infer budget if not provided by policy check string
        if department_budget is None and department in policy_check.__defaults__[0]: # A bit of a hack to get dept_budget_map
             dept_budget_map = { "SALES": 100000.0, "ENGINEERING": 120000.0, "MARKETING": 90000.0, "FINANCE": 80000.0, "HR": 40000.0, "SUPPLY_CHAIN": 60000.0, "LEGAL": 30000.0 }
             department_budget = dept_budget_map.get(department)

        if department_budget is not None and department:
            month_sum = sum(float(h.get("amount", 0.0)) for h in HISTORICAL_EXPENSES
                            if h.get("department", "").upper() == department
                            and (parse_iso(h.get("timestamp","")) or datetime.min).year == incoming_dt.year
                            and (parse_iso(h.get("timestamp","")) or datetime.min).month == incoming_dt.month)
            projected_total = month_sum + amount
            if department_budget > 0:
                ratio = projected_total / float(department_budget)
                if ratio >= OVERSPEND_RATIO_BLOCK:
                    anomalies.append({"type": "overspend", "message": f"Projected spend {projected_total:.2f} exceeds budget {department_budget:.2f}."})
                elif ratio >= OVERSPEND_RATIO_ALERT:
                     anomalies.append({"type": "overspend_warning", "message": f"Projected spend would reach {ratio*100:.1f}% of budget."})

        # 3) Frequency / high volume by same employee
        freq_count = sum(1 for h in HISTORICAL_EXPENSES
                         if h.get("employee_id") == employee_id
                         and (h_ts := parse_iso(h.get("timestamp", "")))
                         and 0 <= (incoming_dt - h_ts).days <= FREQUENT_CLAIMS_WINDOW_DAYS)
        if freq_count >= FREQUENT_CLAIMS_THRESHOLD:
            anomalies.append({"type": "high_frequency", "message": f"Employee has {freq_count} claims in last {FREQUENT_CLAIMS_WINDOW_DAYS} days."})

        # 4) Repeated same-amount across employees
        same_amount_count = sum(1 for h in HISTORICAL_EXPENSES if approx_equal(float(h.get("amount", 0.0)), amount, DUPLICATE_AMOUNT_REL_TOL))
        if same_amount_count >= SAME_AMOUNT_REPEAT_THRESHOLD:
            anomalies.append({"type": "repeated_amount", "message": f"Amount ({amount}) appears {same_amount_count} times in history."})

        # Final decision mutation
        if anomalies and decision.lower() in ["auto-approve", "autoapprove"]:
            decision = "Escalate"
            reason = f"{reason}-FlaggedByAnomalyDetection"

        response = {
            "decision": decision, "reason": reason, "threshold": approval_threshold, "approver_level": approver_level,
            "department_budget": department_budget, "raw_input": expense_data,
            "_anomaly_report": {
                "anomalies_found": len(anomalies) > 0, "anomalies": anomalies, "duplicate_count": len(duplicate_examples),
                f"frequency_count_last_{FREQUENT_CLAIMS_WINDOW_DAYS}_days": freq_count,
                "same_amount_count": same_amount_count, "projected_department_spend": projected_total
            }
        }
        
        # Write to MySQL (if mysql-connector is available)
        if mysql:
            try:
                raw_input = response.get("raw_input", {})
                ar = response.get("_anomaly_report", {})
                conn = mysql.connector.connect(
                    host="sql12.freesqldatabase.com", user="sql12806969", password="4yBTrum1ts",
                    database="sql12806969", port=3306, connection_timeout=5
                )
                cur = conn.cursor()
                # Simplified INSERT statement to avoid potential missing keys in raw_input
                insert_sql = """
                INSERT INTO expense_reports (decision, reason, threshold, approver_level, department_budget,
                employee_id, employee_name, manager_id, amount, anomalies_found, duplicate_count,
                frequency_count_last_7_days, same_amount_count, projected_department_spend)
                VALUES (%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,%s)
                """
                params = (
                    response.get("decision"), response.get("reason"), response.get("threshold"), response.get("approver_level"),
                    response.get("department_budget"), raw_input.get("employee_id"), raw_input.get("employee_name"),
                    raw_input.get("manager_id") or raw_input.get("manager"), raw_input.get("amount"),
                    bool(ar.get("anomalies_found")), ar.get("duplicate_count"), ar.get(f"frequency_count_last_{FREQUENT_CLAIMS_WINDOW_DAYS}_days"),
                    ar.get("same_amount_count"), ar.get("projected_department_spend")
                )
                cur.execute(insert_sql, params)
                conn.commit()
                cur.close()
                conn.close()
            except Exception as db_exc:
                response["_db_error"] = str(db_exc)
        else:
             response["_db_error"] = "mysql-connector-python is not installed. Skipping database write."

        return response
    except Exception as exc:
        logging.error(f"Unexpected error in anomaly_detection: {exc}", exc_info=True)
        return {"error": f"Unexpected error in anomaly_detection: {str(exc)}"}

def email_escalation(data: dict) -> Tuple[bool, str]:
    # --- Credentials (Replace with your actual credentials or use environment variables) ---
    SENDER_EMAIL = "skrahil82@gmail.com"
    APP_PASSWORD = "APP PASSWORD"
    RECEIVER_EMAIL = "shaikhrahil3799@gmail.com"

    if data.get('decision') != 'Escalate':
        return False, "Decision is not 'Escalate'. No email sent."

    # Helper to safely format currency
    def format_currency(value):
        try: return f"₹{float(value):,.2f}"
        except (ValueError, TypeError): return str(value)

    reason = data.get('reason', 'N/A')
    threshold = format_currency(data.get('threshold', 'N/A'))
    approver_level = data.get('approver_level', 'N/A')

    raw_input = data.get('raw_input', {})
    employee_id = raw_input.get('employee_id', 'N/A')
    employee_name = raw_input.get('employee_name', 'N/A')
    amount = format_currency(raw_input.get('amount', 'N/A'))

    html_body = f"""
    <!DOCTYPE html>
    <html>
    <head>
    <style>
        body {{
            font-family: Arial, sans-serif;
            line-height: 1.6;
            color: #333;
        }}
        .container {{
            width: 90%;
            max-width: 600px;
            margin: 20px auto;
            padding: 20px;
            border: 1px solid #ddd;
            border-radius: 10px;
            background-color: #f9f9f9;
        }}
        .header {{
            background-color: #d9534f;
            color: white;
            padding: 10px;
            text-align: center;
            border-radius: 10px 10px 0 0;
        }}
        .content {{
            padding: 20px;
        }}
        .details-table {{
            width: 100%;
            border-collapse: collapse;
            margin-top: 15px;
        }}
        .details-table th, .details-table td {{
            border: 1px solid #ddd;
            padding: 8px;
            text-align: left;
        }}
        .details-table th {{
            background-color: #f2f2f2;
            font-weight: bold;
        }}
        .footer {{
            margin-top: 20px;
            font-size: 0.8em;
            text-align: center;
            color: #777;
        }}
    </style>
    </head>
    <body>
        <div class="container">
            <div class="header">
                <h2>Action Required: Expense Escalation</h2>
            </div>
            <div class="content">
                <p>Dear {approver_level},</p>
                <p>An expense report requires your attention because it has been escalated for the following reason: <strong>{reason}</strong>.</p>
                
                <h3>Escalation Details</h3>
                <table class="details-table">
                    <tr>
                        <th>Reason for Escalation</th>
                        <td>{reason}</td>
                    </tr>
                    <tr>
                        <th>Requested Amount</th>
                        <td>{amount}</td>
                    </tr>
                    <tr>
                        <th>Threshold Exceeded</th>
                        <td>{threshold}</td>
                    </tr>
                </table>
                
                <h3>Original Request Details</h3>
                <table class="details-table">
                    <tr>
                        <th>Employee Name</th>
                        <td>{employee_name}</td>
                    </tr>
                    <tr>
                        <th>Employee ID</th>
                        <td>{employee_id}</td>
                    </tr>
                </table>
                
                <p>Please review this request in the system and take the necessary action.</p>
            </div>
            <div class="footer">
                <p>This is an automated notification. Please do not reply to this email.</p>
            </div>
        </div>
    </body>
    </html>
    """

    message = MIMEMultipart("alternative")
    message["Subject"] = f"Escalation Required: Expense Report from {employee_name}"
    message["From"] = SENDER_EMAIL
    message["To"] = RECEIVER_EMAIL
    message.attach(MIMEText(html_body, "html"))

    try:
        with smtplib.SMTP("smtp.gmail.com", 587) as server:
            server.starttls()
            server.login(SENDER_EMAIL, APP_PASSWORD)
            server.sendmail(SENDER_EMAIL, RECEIVER_EMAIL, message.as_string())
        return True, f"Email successfully sent to {RECEIVER_EMAIL}"
    except smtplib.SMTPAuthenticationError:
        return False, "Authentication failed. Check your email or App Password."
    except Exception as e:
        return False, f"An error occurred while sending the email: {e}"

def cfo_summary_report() -> Dict[str, Any]:
    if not mysql:
        return {"error": "mysql-connector-python is not installed, cannot generate report."}

    config = {'host':'sql12.freesqldatabase.com','database':'sql12806969','user':'sql12806969','password':'4yBTrum1ts','port':3306}
    try:
        conn = mysql.connector.connect(**config, connection_timeout=10)
        cursor = conn.cursor(dictionary=True)
        cursor.execute("SELECT * FROM expense_reports")
        data = cursor.fetchall()
    except mysql.connector.Error as err:
        return {"error": f"Database connection or query failed: {err}"}
    finally:
        if 'cursor' in locals() and cursor: cursor.close()
        if 'conn' in locals() and conn.is_connected(): conn.close()

    if not data:
        return {"summary": "No data found in the expense_reports table."}

    # Custom JSON encoder to handle non-serializable types
    def custom_converter(o):
        if isinstance(o, Decimal): return float(o)
        if isinstance(o, datetime): return o.isoformat()
        raise TypeError(f"Object of type {o.__class__.__name__} is not JSON serializable")

    total_reports = len(data)
    total_expense_amount = sum(item.get('amount', 0) for item in data if item.get('amount') is not None)
    auto_approved_reports = sum(1 for item in data if item.get('decision') == 'AutoApprove')
    escalated_reports = total_reports - auto_approved_reports
    total_auto_approved_amount = sum(item.get('amount', 0) for item in data if item.get('decision') == 'AutoApprove' and item.get('amount') is not None)
    total_escalated_amount = sum(item.get('amount', 0) for item in data if item.get('decision') == 'Escalate' and item.get('amount') is not None)
    reports_with_anomalies = sum(1 for item in data if item.get('anomalies_found'))

    # Build report dictionary
    report = {
        "report_generated_at": datetime.now().isoformat(),
        "data_source": f"{config['database']}.expense_reports",
        "overall_summary": {
            "total_reports_processed": total_reports,
            "total_expense_amount": total_expense_amount,
            "average_expense_amount": f"{(total_expense_amount / total_reports):.2f}" if total_reports > 0 else "0.00"
        },
        "decision_metrics": {
            "auto_approved_reports": {"count": auto_approved_reports, "percentage": f"{(auto_approved_reports / total_reports * 100):.2f}%", "total_amount": total_auto_approved_amount},
            "escalated_for_review": {"count": escalated_reports, "percentage": f"{(escalated_reports / total_reports * 100):.2f}%", "total_amount": total_escalated_amount},
        },
        "risk_and_anomaly_insights": {
            "reports_flagged_with_anomalies": {"count": reports_with_anomalies, "percentage": f"{(reports_with_anomalies / total_reports * 100):.2f}%"},
        }
    }
    # Return dictionary, which will be converted to JSON by Flask
    return json.loads(json.dumps(report, default=custom_converter))


@app.route("/validate", methods=["POST"])
def endpoint_validate():
    data = request.get_json(silent=True)
    if not data: return jsonify({"error": "Invalid JSON body"}), 400
    res = validate_expense_input(data.get("employee_id"), data.get("department"), data.get("amount"), data.get("purpose"), data.get("currency"))
    return jsonify({"result": res}), 200

@app.route("/policy", methods=["POST"])
def endpoint_policy():
    data = request.get_json(silent=True)
    if data is None:
        payload = request.get_data(as_text=True)
        if not payload: return jsonify({"error": "Invalid input — provide JSON or raw string"}), 400
    else:
        payload = data.get("validated_payload") or data.get("payload") or data
    res = policy_check(payload)
    return jsonify({"result": res}), 200


# --- Find this function in your code ---
@app.route("/anomaly", methods=["POST"])
def endpoint_anomaly():
    """
    Runs anomaly detection on the string output from the /policy endpoint.
    Expects a JSON body like: {"policy_result_string": "..."}
    """
    # --- MODIFICATION START ---
    data = request.get_json(silent=True)
    if not data or "policy_result_string" not in data:
        return jsonify({"error": "Request body must be a JSON object with a 'policy_result_string' key."}), 400
    
    policy_result_string = data["policy_result_string"]
    # --- MODIFICATION END ---
    
    if not policy_result_string:
        return jsonify({"error": "The 'policy_result_string' cannot be empty."}), 400

    result = anomaly_detection(policy_result_string)
    if "error" in result:
        # Distinguish between client error (bad input string) and server error
        if "Unrecognized string format" in result.get("error", ""):
            return jsonify(result), 400
        return jsonify(result), 500
        
    return jsonify(result), 200

@app.route("/send-email", methods=["POST"])
def endpoint_send_email():
    """
    Sends an escalation email based on a decision payload.
    Expects a JSON body like the output of the anomaly detection service.
    """
    data = request.get_json(silent=True)
    if not data:
        return jsonify({"error": "Invalid JSON body"}), 400

    success, message = email_escalation(data)
    if success:
        return jsonify({"status": "success", "message": message}), 200
    else:
        # Use 200 OK even for non-escalation, as it's an expected outcome, not a server error
        return jsonify({"status": "skipped", "message": message}), 200

@app.route("/cfo-summary", methods=["GET"])
def endpoint_cfo_summary():
    """
    Generates and returns a CFO summary report from the database.
    """
    report = cfo_summary_report()
    if "error" in report:
        return jsonify(report), 500  # Internal Server Error for DB issues
    return jsonify(report), 200

if __name__ == "__main__":
    # For production, use a proper WSGI server like Gunicorn or uWSGI.
    app.run(host="0.0.0.0", port=5000, debug=True)