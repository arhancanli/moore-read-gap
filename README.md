# A uniform spectral gap for the bosonic Moore-Read parent Hamiltonian

Version 2. New in this version: the bound holds for every flux and every particle number. Version 1 needed a flux above a threshold that was not computed.

| file | content |
|---|---|
| `moore-read-gap.pdf`, `moore-read-gap.tex` | the paper and its source |
| `all-flux/` | the certificates for the sphere at every flux, two programs that check them, controls, logs and a README of its own (new) |
| `data/` | the certificate for the plane, its two programs, controls, logs and a README of its own (as in version 1) |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

## What the paper proves

1. For bosons in the lowest Landau level on a sphere, with a three-body contact interaction normalised so that three particles in contact have energy one, no energy lies strictly between 0 and 1/20. This holds for every magnetic flux Q >= 1 and every number of particles.
2. For every even number N >= 4 of particles at flux N - 2 (filling one) the zero-energy state is unique and is the bosonic Moore-Read state, so every state orthogonal to it costs at least 1/20.
3. In the infinite plane the same Hamiltonian has no energy strictly between 0 and 0.05205, for every number of particles and every angular momentum.
4. For fluxes from 2 to 39 the paper gives a larger constant for each flux, for example 0.8723 at Q = 4 (the numerical value is 0.8727).

The proof reduces these statements to finitely many inequalities between matrices with at most 23 rows and between numbers. For Q = 2 to 39 there is one list for each flux; eight more lists, each for an interval of 1/Q, cover all larger fluxes. Two programs that share no code verify them.

## Limits

- Bosons only. The fermionic Moore-Read state (filling 1/2 or 5/2) is not covered.
- The contact interaction only. The Coulomb interaction and perturbations of the contact interaction are not covered.
- Topological order on the torus and braiding of quasiholes are not discussed.
- The constant 1/20 is not sharp. Numerical energies of small systems are about ten times larger.
- The proof has not been reviewed by a human specialist. The programs check the finite inequalities only; that these imply the gap is proved in the text, and this part has to be read.
- The method was developed for the Laughlin state by others. Section 1.2 and Table 1 of the paper say what is taken from whom.

## How to verify

Python 3.12 or newer. In this folder:

    shasum -a 256 -c SHA256SUMS                    # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r all-flux/requirements.txt

    sh all-flux/verify_all.sh python3 8            # every flux, with controls: about 45 minutes with 8 processes and five hours with one (estimated)
    sh data/verify_all.sh python3                  # the plane, with controls: about six minutes

    cd all-flux                                    # a quick look: the fluxes 2 to 14
    python3 -I code/verA.py cert/q02_14.json.gz    # about 25 seconds; last line: RESULT A ... VERIFIED
    python3 -I code/verB.py cert/q02_14.json.gz    # about 25 seconds; last line: RESULT B ... VERIFIED

The first script must end with `RESULT verify_all PASS`. In the second, both programs must report 63 blocks, (F2) = 0.947949601926 < 1, (F3) < 0.0044922 < 0.02 and g_* >= 0.0520503, and every control must be refused.
`all-flux/README.md` and `data/README.md` describe the files.

## Author, licence, use of AI

Arhan Canli, 23 December 2026 (version 1: 22 December 2026). Paper, programs and data: CC BY 4.0, see `LICENSE`.

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction. No human specialist has reviewed the proof yet. Corrections are welcome: please open an issue.
