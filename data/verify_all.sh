#!/bin/sh
# Runs both programs on the certificate and then the ten negative controls.  usage: sh verify_all.sh [python]
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"; L=verify.log; export OMP_NUM_THREADS=1
{ if command -v sha256sum >/dev/null 2>&1; then sha256sum cert_mr.json.gz cert_Lonly.json.gz progA.py progB.py controls.py; else shasum -a 256 cert_mr.json.gz cert_Lonly.json.gz progA.py progB.py controls.py; fi
"$PY" -I progA.py cert_mr.json.gz --selftest 23
"$PY" -I progB.py cert_mr.json.gz
"$PY" -I controls.py cert_mr.json.gz cert_Lonly.json.gz
echo END; } > "$L" 2>&1
grep '^RESULT' "$L"
