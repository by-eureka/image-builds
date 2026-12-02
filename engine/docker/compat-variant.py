#!/usr/bin/env python3
"""Print the compat variant (a directory under lean/compat/) for a Lean version string.

    python3 docker/compat-variant.py 4.33.0   -> current

`current` is the variant the sources in lean/EurekaEngine/ use (Lean 4.25 and later);
`pre-raw-treemap` is for Lean 4.23 … 4.24 (`String.Pos` positions), `pre-raw` for Lean 4.21 … 4.22
(`String.Pos` positions and `RBNode` JSON objects).
"""
import re
import sys

version = sys.argv[1]
m = re.match(r"(\d+)\.(\d+)\.(\d+)", version)
if not m:
    sys.exit(f"bad version {version}")
major, minor, _ = (int(x) for x in m.groups())
if (major, minor) < (4, 23):
    print("pre-raw")
elif (major, minor) < (4, 25):
    print("pre-raw-treemap")
else:
    print("current")
