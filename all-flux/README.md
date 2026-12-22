# Certificates for every flux

This folder contains the finite part of the proof that H^2 >= H/20 for every flux Q >= 1 and every particle number N (Theorem 9.9 of the paper), and everything needed to check it.
Section 9 proves that the conditions (F1_u), (F2_u), (F3_u) at u = 1/Q imply the bound for every N. The programs check these conditions from the certificate files alone. Q = 1 needs no certificate.

## Files

| file | content |
|---|---|
| `cert/q02_14.json.gz`, `q15_26`, `q27_39` | one set of data for each flux Q = 2..14, 15..26, 27..39 |
| `cert/r000_400.json.gz` | the interval 0 <= 1/Q <= 1/400, that is all Q >= 400 |
| `cert/r400_200`, `r200_133`, `r133_100`, `r100_080`, `r080_067`, `r067_050`, `r050_040` | the intervals of 1/Q from 1/400 to 1/40; the end points are listed in Table 7 |
| `cert/ctl_seg.json.gz` | a small certificate for 1/27 <= 1/Q <= 1/25, used only to make controls |
| `code/verA.py`, `code/pricesA.py` | program A: exact dimensions, 600-bit balls, Bernstein coefficients of the exact degree |
| `code/verB.py`, `code/pricesB.py` | program B: explicit states of three to six particles, 300-bit balls, interpolation with an error bound; shares no code with program A |
| `code/table.py` | compares the logs of both programs and checks that every integer Q >= 2 is covered |
| `code/controls.py`, `code/run_controls.py` | make and run 29 control certificates: 2 unchanged, 27 changed |
| `reference/` | the logs of our runs (`controls_1.log`: single fluxes and one interval; `controls_2.log`: the interval at 1/Q = 0) |
| `verify_all.sh` | runs everything, independent parts in parallel |
| `requirements.txt`, `SHA256SUMS` | the two Python packages; checksums of all other files |

The format of the certificates is described in Sections 11.1 and 11.4 of the paper.

## How to check

Needed: Python 3.12 or newer, `python-flint` 0.9.0, `numpy` 2.5.4.

    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 8                  # everything, eight parts at a time
    sh verify_all.sh python3 8 certificates     # without the controls

The first argument must be a command or an absolute path, for example `$(pwd)/venv/bin/python`.

The last line must be `RESULT verify_all PASS`. One file at a time, for example:

    python3 -I code/verA.py cert/q02_14.json.gz       # about 25 seconds
    python3 -I code/verB.py cert/q02_14.json.gz       # about 25 seconds

Both must end with `VERIFIED ... bad []`. The expected bounds are in `reference/table.log`; the smallest is 0.05162.

## Run time

One processor core and less than 1 GB of memory for each part. Our times (Apple silicon, a machine that was busy with other work):

| part | program A | program B |
|---|---|---|
| `q02_14`, `q15_26`, `q27_39` | 25 s, 75 s, 112 s | 23 s, 104 s, 216 s |
| each interval | about 2 min | 12 to 22 min |
| all eleven files | 20 min | 2 h 10 min |
| all controls | 18 min | 2 h 30 min |

With eight parts in parallel the whole takes about 45 minutes (estimated from the times of the single parts).
The logs were made with Python 3.12.13, python-flint 0.9.0 (FLINT 3.6.0) and numpy 2.5.4 on macOS (arm64).

## Remarks

- Both programs print the SHA-256 checksum of the certificate and of themselves. `table.py` compares the first with the file.
- The programs are byte for byte the ones that made the reference logs. So their comments still use the numbering of an earlier draft. "EXPLICIT-20261222.md, sections 3 and 4" means Section 9 of the paper; "Lemma 2.2" is Lemma 4.5, "Lemma 4.3" is Lemma 6.3, "Lemma 4.6" is equation (6.4).
- Earlier versions of the eight interval files were refused by program B. Section 11.5 of the paper says why, and what was changed. The programs were not changed.
- For the intervals with 1/Q >= 1/200 the bounds on (F2_u) and (F3_u) are computed at every integer Q in the interval, not at real values in between.
- The programs check the finite conditions. That these imply the bound for every N is proved in the paper.
