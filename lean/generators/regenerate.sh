#!/bin/sh
# Writes the 139 files of ../generated anew from the certificate in ../../data and compares them byte by byte.
#   sh regenerate.sh [PYTHON]        PYTHON: Python 3.12 or newer with python-flint and mpmath; the new files go to the folder new
here=$(cd "$(dirname "$0")" && pwd); py=${1:-python3}; data=$here/../../data; out=$here/new
mkdir -p "$out" && cd "$out" || exit 1
"$py" -I "$here/dump_blocks.py" "$data" blocks.json > dump_blocks.log && "$py" -I "$here/gen_cert.py" blocks.json . > gen_cert.log &&
"$py" -I "$here/gen_entry.py" "$data" blocks.json . > gen_entry.log && "$py" -I "$here/gen_span.py" . > gen_span.log &&
"$py" -I "$here/gen_final.py" "$data" . > gen_final.log && "$py" -I "$here/gen_eta.py" "$data" > gen_eta.log || { echo "FAILED: see the logs in $out"; exit 1; }
n=0; bad=0
for f in "$here"/../generated/*.lean; do cmp -s "$f" "$(basename "$f")" && n=$((n+1)) || { bad=1; echo "DIFFERENT $(basename "$f")"; }; done
[ $bad = 0 ] && [ "$(ls ./*.lean | wc -l)" -eq $n ] && echo "OK: $n files, all identical to generated/" || { echo "FAILED"; exit 1; }
