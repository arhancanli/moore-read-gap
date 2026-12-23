#!/bin/sh
# Compiles the 169 files one after the other in the order of order.txt, then the three files of Sanity, compares the printed definitions,
# statements and axioms with statements.txt, and runs the control.
#   sh build.sh                    uses the Mathlib of this folder (once before: lake exe cache get)
#   sh build.sh PROJECT            uses the Mathlib of another Lean project with Mathlib v4.35.0; nothing is written there
#   sh build.sh PROJECT STEP ...   only these steps: names of files without .lean, or statements, or control
# Results go to the folder build. A file whose result is there already is skipped, so the script can be stopped and started again;
# delete the folder build to begin anew.
# Memory: Lean counts the 5 GB of memory-mapped files of Mathlib against its limit -M. So the files that import all of Mathlib ("large" in
# order.txt) get -M 7500 and one thread, the others -M 4600 and two threads. The variable LEAN_OPTS replaces both settings.
# A run that stops at the memory limit without an error message is repeated, at most three times.
here=$(cd "$(dirname "$0")" && pwd); project=${1:-$here}; [ $# -gt 0 ] && shift
steps=${*:-$(cut -d' ' -f1 "$here/order.txt") SanityA SanityB SanityC statements control}
out=$here/build; mkdir -p "$out"
cd "$project" || exit 1
command -v lake > /dev/null || { echo "FAILED: lake not found; install elan and open a new terminal"; exit 1; }
base=$(lake env printenv LEAN_PATH) || { echo "FAILED: no Lean project with Mathlib in $project"; exit 1; }
run() { LEAN_PATH=$base:$out lake env sh -c 'LEAN_PATH=$1; export LEAN_PATH; shift; exec lean "$@"' sh "$base:$out" "$@"; }
for s in $steps; do
  t=$(date +%s)
  case $s in
  statements)
    run "--root=$here" ${LEAN_OPTS:--j1 -M7500} "$here/Statements.lean" > "$out/statements.txt" 2>&1 && cmp "$out/statements.txt" "$here/statements.txt" || { echo "FAILED: the output build/statements.txt is not statements.txt"; exit 1; }
    echo "OK statements: definitions, statements and axioms as in statements.txt" ;;
  control)
    run "--root=$here" ${LEAN_OPTS:--j2 -M4600} "$here/Control.lean" > "$out/control.log" 2>&1 && { echo "FAILED: the wrong statements were accepted"; exit 1; }
    want=$(grep -n '^theorem planted' "$here/Control.lean" | cut -d: -f1 | wc -l); got=$(grep -c 'Control\.lean:[0-9]*:[0-9]*: error' "$out/control.log")
    [ "$got" -eq "$want" ] || { echo "FAILED: the control is not as expected, see build/control.log"; exit 1; }
    echo "OK control: Lean refuses both wrong statements" ;;
  *)
    [ -f "$out/$s.olean" ] && continue
    set -- $(grep "^$s " "$here/order.txt"); dir=${2:-Sanity}; size=${3:-large}
    if [ $size = large ]; then opts=${LEAN_OPTS:--j1 -M7500}; else opts=${LEAN_OPTS:--j2 -M4600}; fi
    for try in 1 2 3; do
      run "--root=$here/$dir" $opts -o "$out/$s.new" "$here/$dir/$s.lean" > "$out/$s.log" 2>&1 && { mv "$out/$s.new" "$out/$s.olean"; break; }
      grep -q ': error' "$out/$s.log" && ! grep -qi 'memory' "$out/$s.log" && break
    done
    [ -f "$out/$s.olean" ] || { echo "FAILED $s, see build/$s.log"; grep -E ': error|memory' "$out/$s.log" | head -5; exit 1; }
    echo "OK $s ($(( $(date +%s) - t )) s)" ;;
  esac
done
echo "DONE"
