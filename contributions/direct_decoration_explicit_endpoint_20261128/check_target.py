"""Check the exact open target and execute the repository's actual show command."""
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
TARGET = "DIRECT_DECORATION_END_PRIME_END_COFINALITY"
rows = {r["id"]: r for r in json.loads((ROOT / "ledger.json").read_text(encoding="utf-8"))["obligations"]}
assert rows[TARGET]["status"] == "open"
assert "cofinal at one external prime end, including endpoint addresses" in rows[TARGET]["statement"]
pending = list(rows[TARGET]["deps"])
seen = set()
while pending:
    key = pending.pop()
    if key in seen:
        continue
    seen.add(key)
    assert rows[key]["status"] in ("proved", "imported"), key
    pending.extend(rows[key]["deps"])
subprocess.run([sys.executable, "-B", "code/contribute.py", "show", TARGET], cwd=ROOT, check=True)
print("Verified exact open ledger target and closed dependency chain; Lean CI checks the proof.")
