#!/usr/bin/env python3
"""Verify that both pins are registered by the archive's own lean-add command.

The connector-prepared registration must be exactly idempotent, not just
accepted by a hand-written approximation of the theorem index.
"""
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[2]
packet = Path(__file__).resolve().parent.relative_to(root).as_posix()
modules = (
    "formalization/weighted/Pin_KKL_STATIONARY_FINAL_FIXED_COMPONENT_EXIT.lean",
    "formalization/weighted/Pin_KKL_STATIONARY_TYPED_BOUNDED_DEGREE_PUSHFORWARD.lean",
)
registration = (
    "formalization/weighted/lakefile.toml",
    "formalization/physical_bridge_index.json",
    "formalization/physical_bridge_sources.tsv",
    packet + "/NOTE.md",
)
before = {p: (root / p).read_bytes() for p in registration}
for module in modules:
    subprocess.run(
        [sys.executable, "-B", "code/contribute.py", "lean-add", module,
         "--packet", packet],
        cwd=root, check=True,
    )
changed = [p for p in registration if (root / p).read_bytes() != before[p]]
if changed:
    raise SystemExit("lean-add registration was not idempotent: " + ", ".join(changed))
print("Verified both exact lean-add registrations; all four registration files unchanged.")
