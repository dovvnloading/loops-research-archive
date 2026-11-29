"""Check target readiness and run the repository's show command."""
import json
import subprocess
import sys
from pathlib import Path
root = Path(__file__).resolve().parents[2]
rows = {row["id"]: row for row in json.loads((root/"ledger.json").read_text(encoding="utf-8"))["obligations"]}
target = "KKL_NATIVE_WAVE_WANDERERS_QUERY_SCHEMA_BOUNDARY_MAP"
todo = ["MLC"]
seen = set()
while todo:
    row = todo.pop()
    if row in seen:
        continue
    seen.add(row)
    todo.extend(rows[row]["deps"])
    if rows[row].get("hyp","none") != "none":
        todo.extend(x.strip() for x in rows[row]["hyp"].split(","))
assert target in seen
assert rows[target]["status"] == "open"
assert all(rows[d]["status"] in {"proved","imported"} for d in rows[target]["deps"])
subprocess.run([sys.executable,"code/contribute.py","show",target],cwd=root,check=True)
print("Confirmed selected open MLC dependency and closed prerequisites.")
