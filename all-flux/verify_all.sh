#!/bin/sh
# Checks everything in this folder.  usage: sh verify_all.sh [python] [parallel jobs] [all|certificates|controls]
# Independent parts run in parallel, one processor core each.  Logs: ver?_NAME.log, table.log, table_hole.log, controls.log.
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"; J="${2:-4}"; W="${3:-all}"; export PY OMP_NUM_THREADS=1; OK=1
N="r050_040 r067_050 r080_067 r100_080 r133_100 r200_133 r400_200 r000_400 q27_39 q15_26 q02_14"
if command -v sha256sum >/dev/null 2>&1; then S="sha256sum"; else S="shasum -a 256"; fi
$S -c SHA256SUMS >/dev/null 2>&1 && echo "checksums OK" || { echo "RESULT checksums FAIL"; exit 1; }
if [ "$W" != controls ]; then
  rm -f verA_*.log verB_*.log table.log table_hole.log
  for v in B A; do for c in $N; do echo "$v $c"; done; done | xargs -P "$J" -n 2 sh -c '"$PY" -I "code/ver$1.py" "cert/$2.json.gz" > "ver$1_$2.log" 2>&1; grep "^RESULT" "ver$1_$2.log" || echo "RESULT $1 $2 NO RESULT"' _
  [ "$(cat verA_*.log verB_*.log | grep -c '^RESULT [AB] .* VERIFIED .*bad \[\]')" = 22 ] || OK=0
  L="$(echo $N | tr ' ' ',')"
  "$PY" -I code/table.py "$L" > table.log; tail -1 table.log; grep -q '^RESULT table COMPLETE' table.log || OK=0
  "$PY" -I code/table.py "$(echo "$L" | sed 's/r100_080,//')" > table_hole.log; echo "without r100_080 (must be INCOMPLETE): $(tail -1 table_hole.log)"; grep -q '^RESULT table INCOMPLETE' table_hole.log || OK=0
fi
if [ "$W" != certificates ]; then
  "$PY" -I code/controls.py cert/q15_26.json.gz 26 cert/ctl_seg.json.gz cert/r000_400.json.gz 16795475/1073741824 11196983/1073741824 795777/1073741824
  "$PY" -I code/run_controls.py ok,p_,s_,z_ controls.log "$J"; tail -1 controls.log; grep -q '^RESULT controls .* as expected 58 of 58' controls.log || OK=0
fi
[ "$OK" = 1 ] && echo "RESULT verify_all PASS ($W)" || { echo "RESULT verify_all FAIL ($W)"; exit 1; }
