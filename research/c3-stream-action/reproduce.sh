#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
if [ "$#" -gt 0 ]; then
  input="$(realpath "$1")"
else
  input="$tmp/moments.txt"
  python3 "$src/../c3-age/rebuild.py" "$input"
fi
cd "$tmp"
python3 -B "$src/probe.py" "$input" 32
cmp stream.csv "$src/stream.csv"
echo 'Stream CSV reproduced.'
