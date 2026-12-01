#!/usr/bin/env python3
"""Run the repository's real lean-add command; require idempotent registration.

This is an intake diagnostic, not a mathematical certificate.
"""
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
PACKET = "contributions/pin_native_kkl_mci_20261130"
MODULE = "formalization/weighted/Pin_KKL_STATIONARY_SELECTED_PREDECESSOR_MARKED_COMPONENT_INCIDENCE.lean"
REGISTERED = (
    "formalization/weighted/lakefile.toml",
    "formalization/physical_bridge_index.json",
    "formalization/physical_bridge_sources.tsv",
    f"{PACKET}/NOTE.md",
)

before = {name: (ROOT / name).read_bytes() for name in REGISTERED}
try:
    subprocess.run(
        [sys.executable, "-B", "code/contribute.py", "lean-add", MODULE,
         "--packet", PACKET],
        cwd=ROOT,
        check=True,
    )
    changed = [name for name, data in before.items()
               if (ROOT / name).read_bytes() != data]
    if changed:
        raise SystemExit("Non-idempotent lean-add registration: " + ", ".join(changed))
finally:
    for name, data in before.items():
        file = ROOT / name
        if file.read_bytes() != data:
            file.write_bytes(data)

print("Actual contribute.py lean-add completed; all four registered files are unchanged.")
