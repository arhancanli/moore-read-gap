#!/bin/sh
# A second pass over the files compiled by build.sh: leanchecker, a program that comes with the Lean toolchain, has the kernel check every
# declaration of the compiled files once more.
#   sh recheck.sh [PROJECT [NAME ...]]      PROJECT as in build.sh; NAME: names of files without .lean
here=$(cd "$(dirname "$0")" && pwd); project=${1:-$here}; [ $# -gt 0 ] && shift
steps=${*:-$(cut -d' ' -f1 "$here/order.txt") SanityA SanityB SanityC}
out=$here/build
cd "$project" || exit 1
command -v lake > /dev/null || { echo "FAILED: lake not found; install elan and open a new terminal"; exit 1; }
base=$(lake env printenv LEAN_PATH) || exit 1
bin=$(dirname "$(lake env sh -c 'elan which lean 2>/dev/null || command -v lean')")
LEAN_PATH=$base:$out; export LEAN_PATH
for s in $steps; do
  t=$(date +%s)
  "$bin/leanchecker" "$s" > "$out/$s.check" 2>&1 || { echo "FAILED leanchecker $s"; cat "$out/$s.check"; exit 1; }
  echo "OK $s ($(( $(date +%s) - t )) s)"
done
echo "DONE"
