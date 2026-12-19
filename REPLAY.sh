#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
if command -v shasum >/dev/null; then shasum -a 256 -c SHA256SUMS.txt; else sha256sum -c SHA256SUMS.txt; fi
python3 -B -W error checks.py
python3 -B -W error flow_test.py
python3 -B -W error direct_map.py
here="$(pwd)"
(cd "$MATHLIB_ROOT" && lake env lean "$here/PingPong.lean")
(cd "$MATHLIB_ROOT" && lake env lean "$here/ExplicitPDE.lean")
echo "REPLAY FINISHED"
