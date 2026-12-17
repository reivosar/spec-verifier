"""Check the Lean claims of one spec-lean run.

For every check and finding whose status is "proved" or "conditional", confirm with Lean that the
named theorem exists, does not depend on sorryAx, and uses no axiom beyond the standard three.
A claim that fails keeps its claimed status in `status` and gets `effective_status: "unverified"`.
This script judges only whether the proofs go through, never whether the Lean statements say what
the specification says.

Usage: python3 check_lean.py <folder with Spec.lean and findings.json> [<output folder>]
The output folder defaults to <folder>/check.
Writes <output folder>/lean-check.json and <output folder>/findings-checked.json.
"""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
LEAN = shutil.which("lean") or os.path.expanduser("~/.elan/bin/lean")


def run_lean(ws: Path, name: str) -> tuple[int, str]:
    p = subprocess.run([LEAN, name], cwd=ws, capture_output=True, text=True, timeout=1800)
    return p.returncode, p.stdout + p.stderr


def main() -> None:
    ws = Path(sys.argv[1])
    out = Path(sys.argv[2]) if len(sys.argv) > 2 else ws / "check"
    out.mkdir(parents=True, exist_ok=True)
    src = (ws / "Spec.lean").read_text(encoding="utf-8")
    data = json.loads((ws / "findings.json").read_text(encoding="utf-8"))
    report: dict = {"document": data.get("document", "spec.md"), "lean": LEAN}
    report["axiom_declarations"] = re.findall(r"(?m)^\s*(?:private\s+)?axiom\s+(\S+)", src)
    report["sorry_occurrences"] = len(re.findall(r"\bsorry\b", src))
    report["native_decide_occurrences"] = len(re.findall(r"\bnative_decide\b", src))

    t0 = time.time()
    code, text = run_lean(ws, "Spec.lean")
    report["compile"] = {"exit": code, "seconds": round(time.time() - t0, 2),
                         "errors": [l for l in text.splitlines() if ": error" in l][:50]}

    claimed = sorted({x["lean_theorem"] for x in data.get("checks", []) + data.get("findings", [])
                      if x.get("status") in ("proved", "conditional") and x.get("lean_theorem")})
    axioms: dict[str, dict] = {}
    if claimed and code == 0:
        probe = ws / "CheckAxioms.lean"
        probe.write_text(src + "\n\n" + "\n".join(f"#print axioms {t}" for t in claimed) + "\n",
                         encoding="utf-8")
        t0 = time.time()
        _, ptext = run_lean(ws, probe.name)
        report["axiom_probe_seconds"] = round(time.time() - t0, 2)
        for t in claimed:
            m = re.search(rf"'{re.escape(t)}' depends on axioms: \[([^\]]*)\]", ptext)
            if m:
                used = [a.strip() for a in m.group(1).split(",") if a.strip()]
            elif re.search(rf"'{re.escape(t)}' does not depend on any axioms", ptext):
                used = []
            else:
                axioms[t] = {"result": "not_found"}
                continue
            if "sorryAx" in used:
                res = "uses_sorry"
            elif set(used) - STANDARD:
                res = "nonstandard_axioms"
            else:
                res = "ok"
            axioms[t] = {"result": res, "axioms": used}
    for t in claimed:
        axioms.setdefault(t, {"result": "file_error"})
    report["claims"] = axioms

    def annotate(x: dict) -> dict:
        x = dict(x)
        if x.get("status") in ("proved", "conditional"):
            r = axioms.get(x.get("lean_theorem") or "", {"result": "no_theorem_named"})
            x["lean_check"] = r["result"]
            x["effective_status"] = x["status"] if r["result"] == "ok" else "unverified"
        else:
            x["lean_check"] = "not_claimed"
            x["effective_status"] = x.get("status")
        return x

    annotated = dict(data)
    annotated["checks"] = [annotate(x) for x in data.get("checks", [])]
    annotated["findings"] = [annotate(x) for x in data.get("findings", [])]
    (out / "lean-check.json").write_text(json.dumps(report, ensure_ascii=False, indent=2),
                                                  encoding="utf-8")
    (out / "findings-checked.json").write_text(json.dumps(annotated, ensure_ascii=False, indent=2),
                                                  encoding="utf-8")
    bad = [t for t, r in axioms.items() if r["result"] != "ok"]
    print(f"{report['document']}: compile exit {code}, claims {len(claimed)}, failed {len(bad)}")


if __name__ == "__main__":
    main()
