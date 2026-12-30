# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
# SPDX-License-Identifier: Apache-2.0

"""Rebind a report to the consumer's request and independently check issued choices."""
import argparse
import json
from pathlib import Path
from models import read_request
from planner import plan
from reference import check
from obstructions import check_obstruction


def verify(req,report):
    if type(report) is not dict:
        raise ValueError("expected a JSON result object")
    expected=plan(req,audit="menu" in report,refined=report.get("enclosure")=="local-four-panel")
    if json.dumps(expected,sort_keys=True)!=json.dumps(report,sort_keys=True):
        raise ValueError("report differs from recomputed request and policy")
    audit=check(req,report)
    if audit is not None and not audit["meets_target"]:
        return {"status":"INDEPENDENT_BOUND_INCONCLUSIVE","reference":audit}
    lower=check_obstruction(req,report)
    if lower is not None and not lower["verified"]:
        return {"status":"INDEPENDENT_OBSTRUCTION_INCONCLUSIVE","obstruction_reference":lower}
    return {"status":"REPLAY_MATCH","reference":audit,"obstruction_reference":lower}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("request",type=Path)
    parser.add_argument("report",type=Path)
    args=parser.parse_args()
    try:
        result=verify(read_request(args.request),read_request(args.report,limit=16_000_000))
        print(json.dumps(result,indent=2))
        if result["status"]!="REPLAY_MATCH":
            parser.exit(1)
    except (ValueError,TypeError,ZeroDivisionError) as err:
        parser.exit(2,f"verify: {err}\n")
