"""Verify the target and run the repository's exact ledger inspection command."""
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
TARGET = "DIRECT_DECORATION_END_PRIME_END_COFINALITY"
rows = {r["id"]: r for r in json.loads((ROOT / "ledger.json").read_text(encoding="utf-8"))["obligations"]}
for name in ("DIRECT_DECORATION_PULLBACK_COMPACTIFICATION", "KL_DECORATION_ESCAPE_PUZZLE",
             "FIRST_DECORATION_SCALE_ESCAPE_ATLAS", "DOUADY_HUBBARD_QL_EXTERNAL_PRIME_END_EXACTNESS",
             "PRIME_END_RETURN", "DYADIC_BOTTCHER_EXTERNAL_TRACE_ISOMETRY"):
    assert rows[name]["status"] in ("proved", "imported"), name
assert TARGET in rows
subprocess.run([sys.executable, "-B", "code/contribute.py", "show", TARGET], cwd=ROOT, check=True)
print("Verified the target and closed geometric dependency statuses; weighted Lean checks the proof.")
