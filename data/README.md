# Data for "A uniform spectral gap for the bosonic Moore-Read parent Hamiltonian"

This folder contains the certificate of Section 10 of the paper and everything needed to check it.
The proof uses inequalities (F1), (F2), (F3) of Section 8. Both programs below check all three from the certificate file alone.

## Files

| file | content |
|---|---|
| `cert_mr.json.gz` | the certificate: 3673 operators in 75 families and the allowances (format: Section 10.1) |
| `progA.py` | program A: exact rational arithmetic, normal ordering, LDL^T elimination |
| `progB.py` | program B: 200-bit ball arithmetic, explicit states of three to six particles, Gershgorin's theorem; shares no code with program A |
| `controls.py` | ten negative controls: nine changed certificates and one changed formula; both programs must refuse all of them |
| `cert_Lonly.json.gz` | used by one control: the best certificate found with operators of shape (A) only, at cut-off 10; it must be refused |
| `verify_all.sh` | runs both programs and all controls, writes `verify.log`, prints the result lines |
| `verify_reference.log` | the output of `verify_all.sh` on our machine |
| `exact_diagonalisation.py`, `exact_diagonalisation.log` | floating-point energies of 132 pairs (N,Q) for Section 11; not used in the proof |
| `requirements.txt` | the two Python packages |
| `LICENSE.txt` | the licence of the programs and of the data |
| `SHA256SUMS` | checksums of all other files |

## How to check

Needed: Python 3.12 or newer (the pinned `numpy` 2.5.4 does not install on older versions), `python-flint`, `numpy`.
The exact diagonalisation also needs `scipy` (`python3 -m pip install scipy==1.18.1`).

    python3 -m pip install -r requirements.txt
    shasum -a 256 -c SHA256SUMS                          # or: sha256sum -c SHA256SUMS
    python3 -I progA.py cert_mr.json.gz                  # last line: RESULT A VERIFIED ...
    python3 -I progB.py cert_mr.json.gz                  # last line: RESULT B VERIFIED ...
    python3 -I progA.py cert_mr.json.gz --selftest 23    # also tests C_4, C_5, C_6 against H^2, exactly
    sh verify_all.sh python3                             # everything, with the controls

Expected result of both programs: 63 blocks, (F2) = 0.947949601926 < 1, (F3) < 0.0044922 < 0.02 = theta, g_* >= 0.0520503.
The last line of `verify_all.sh` before `END` must be `RESULT CONTROLS all refused by both programs: True ...`.

## Run time and versions

One processor core and less than 2 GB of memory are enough. Program A takes about 10 seconds, program B about 25 seconds,
the self-test about 20 seconds more, and `verify_all.sh` about six minutes.
The logs were made with Python 3.12.13, python-flint 0.9.0 (FLINT 3.6.0), numpy 2.5.4 and scipy 1.18.1 on macOS (arm64).

    python3 exact_diagonalisation.py 3200                # about one minute; optional

## What the programs do not check

They check the finite inequalities. That these inequalities imply the gap for every particle number and all large flux is proved in the paper.
