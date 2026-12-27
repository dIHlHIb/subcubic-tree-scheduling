#!/bin/sh
set -eu
CDPATH=''
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
python3 -B check.py
python3 -B audit.py
exec sh lean/build.sh
