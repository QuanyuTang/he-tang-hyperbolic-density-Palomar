#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

prefix=$(lean --print-prefix)
config=$(mktemp)
trap 'rm -f "$config"' EXIT

python3 - "$config" "$prefix" <<'PY'
import json
from pathlib import Path
import sys

output, prefix = map(Path, sys.argv[1:])
config = json.loads(Path("comparator.json").read_text(encoding="utf-8"))
config["external_kernels"] = {
    "nanoda": [str(prefix / "bin" / "nanoda_bin")],
    "con-ron": [str(prefix / "bin" / "con-ron")],
}
output.write_text(json.dumps(config), encoding="utf-8")
PY

lake comparator --config "$config"
