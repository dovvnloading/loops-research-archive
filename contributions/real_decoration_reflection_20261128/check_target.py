"""Print the exact ledger row and verify that this contribution stays on the MLC path."""
import json
from pathlib import Path
import subprocess
import sys

ID = "DIRECT_DECORATION_END_PRIME_END_COFINALITY"
root = Path(__file__).resolve().parents[2]
subprocess.run([sys.executable, "code/contribute.py", "show", ID], cwd=root, check=True)
ledger = json.loads((root / "ledger.json").read_text(encoding="utf-8"))
rows = {row["id"]: row for row in ledger["obligations"]}
def deps(row):
    return row["deps"] + ([] if row.get("hyp", "none") == "none" else [x.strip() for x in row["hyp"].split(",")])
assert rows[ID]["status"] == "open"
assert all(rows[d]["status"] in {"proved", "imported"} for d in deps(rows[ID]))
seen = set()
todo = ["MLC"]
while todo:
    item = todo.pop()
    if item not in seen:
        seen.add(item)
        todo.extend(deps(rows[item]))
assert ID in seen
print("Verified target is open, ready, and upstream of MLC; no research_updates used.")
