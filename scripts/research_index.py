"""Join the dated PR review to the archive. Only ledger.json supplies status."""
from __future__ import annotations

from collections import Counter, defaultdict
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "code"))
from contribute import Ledger, ledger_ids, parse_note, tracked  # noqa: E402

RESPONSE = "H2_RESPONSE_REALIZATION"
WAVE = "H2_VIRTUAL_LONG_ITERATE_WAVE"


def ancestors(graph, key):
    """Walk through conditional claims as well as open rows, counting each ID once."""
    seen = {key}
    pending = [key]
    while pending:
        for item in graph[pending.pop()]:
            if item not in seen:
                pending.append(item)
                seen.add(item)
    return seen - {key}


def build_index(root, files):
    ledger = Ledger(root)
    review = json.loads((root / "docs/research_review.json").read_text(encoding="utf-8"))
    updates = {row["id"] for row in ledger.updates}
    known = ledger.by_id.keys() | updates
    opened = {row["id"] for row in ledger.open_rows()}
    mlc = ancestors(ledger.pre, "MLC")
    response = ancestors(ledger.pre, RESPONSE) & opened & mlc
    wave = ancestors(ledger.pre, WAVE) & opened & mlc
    ready = {row["id"] for row in ledger.ready()}

    notes = defaultdict(list)
    paths = sorted(f for f in files if re.fullmatch(r"contributions/[^/]+/NOTE\.md", f))
    for path in paths:
        text = (root / path).read_text(encoding="utf-8")
        meta, _ = parse_note(text)
        ids = ledger_ids(meta)
        if not ids or set(ids) - known:
            raise ValueError(f"Missing or unknown ledger target in {path}")
        title = re.search(r"^# (.+)$", text, re.MULTILINE)
        for key in dict.fromkeys(ids):
            notes[key].append({"path": path, "title": title[1] if title else path.split("/")[1]})

    seen = set()
    states = Counter(dict.fromkeys(("open", "closed", "merged", "draft"), 0))
    assigned = set()
    for topic in review["topics"]:
        for key, pulls in topic["targets"].items():
            if key not in known or key in assigned:
                raise ValueError(f"Unknown or duplicated review target {key}")
            assigned.add(key)
            for pull in pulls:
                number, state = pull["number"], pull["state"]
                if number in seen or state not in {"merged", "closed", "open", "draft"}:
                    raise ValueError(f"Duplicated PR or invalid disposition for #{number}")
                seen.add(number)
                states[state] += 1
    # New packets remain discoverable before the next editorial review.
    other = sorted(notes.keys() - assigned)
    if other:
        review["topics"].append({
            "title": "Other contributions",
            "question": "Which additional targets have source notes?",
            "finding": "These targets have no topic assignment in the dated review.",
            "next": "Read the claim and its boundary together.",
            "targets": {key: [] for key in other},
        })

    groups = {
        "Shared": response & wave,
        "Response only": response - wave,
        "Long Wave only": wave - response,
        "Other MLC prerequisites": (mlc & opened) - response - wave,
    }
    shared = groups["Shared"]
    # Last common open rows in the partial order, before branch-specific work.
    endpoints = sorted(k for k in shared if not (ledger.downstream(k) & shared))
    return {
        **review, "notes": notes, "note_count": len(paths), "states": states,
        "mlc": sorted(mlc), "open_count": len(mlc & opened), "ledger_open_count": len(opened),
        "groups": {label: sorted(keys) for label, keys in groups.items()},
        "endpoints": endpoints,
        "ready": sorted(ready & mlc),
    }


if __name__ == "__main__":
    print(json.dumps(build_index(ROOT, tracked(ROOT)), indent=2, ensure_ascii=False))
