"""Verify the chosen obligation against the actual ledger and print its full description."""
import json
import subprocess
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[2]
rows = {row["id"]:row for row in json.loads((root/"ledger.json").read_text(encoding="utf-8"))["obligations"]}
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
assert "MAPPING_TELESCOPE" in seen
assert rows["MAPPING_TELESCOPE"]["status"] == "open"
for dep in rows["MAPPING_TELESCOPE"]["deps"] + ["KL_CANONICAL_LOCALIZATION_FORCED_COLLISION","PERIODICALLY_REPELLING_PQL_FILLED_JULIA_EMPTY_INTERIOR"]:
    assert rows[dep]["status"] in {"proved","imported"}, dep
subprocess.run([sys.executable,"code/contribute.py","show","MAPPING_TELESCOPE"],cwd=root,check=True)
print("Confirmed selected open MLC dependency and closed prerequisites.")
