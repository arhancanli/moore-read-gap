# A uniform spectral gap for the bosonic Moore-Read parent Hamiltonian

| file | content |
|---|---|
| `moore-read-gap.pdf`, `moore-read-gap.tex` | the paper and its source |
| `data/` | the certificate, two programs that check it, controls, logs and a README of its own |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

## What the paper proves

1. For bosons in the lowest Landau level on a sphere, with a three-body contact interaction normalised so that three particles in contact have energy one, no energy lies strictly between 0 and 1/20; this holds for every number of particles once the magnetic flux exceeds a threshold that does not depend on the number of particles.
2. For an even number N of particles at flux N - 2 (filling one), above this threshold, the zero-energy state is unique and is the bosonic Moore-Read state, so every state orthogonal to it costs at least 1/20.
3. In the infinite plane the same Hamiltonian has no energy strictly between 0 and 0.05205, for every number of particles and every angular momentum.
4. The proof reduces these statements to 63 inequalities between matrices and two inequalities between numbers, and two programs that share no code verify them from the certificate in `data/`.

## Limits

- Bosons only. The fermionic Moore-Read state (filling 1/2 or 5/2) is not covered.
- The contact interaction only. The Coulomb interaction and perturbations of the contact interaction are not covered.
- Large flux only, and the threshold is not computed. So the constant 1/20 is not proved for any particular finite system on the sphere. (For all fluxes together the paper proves a positive lower bound without a value.)
- Topological order on the torus and braiding of quasiholes are not discussed.
- The constant is not sharp. Numerical energies of small systems are about ten times larger.
- The proof has not been reviewed by a human specialist. The programs check the finite inequalities only; that these imply the gap is proved in the text, and this part has to be read.
- The method was developed for the Laughlin state by others. Section 1.2 and Table 1 of the paper say what is taken from whom.

## How to verify

Python 3.12 or newer. In this folder:

    shasum -a 256 -c SHA256SUMS             # or: sha256sum -c SHA256SUMS
    cd data
    python3 -m pip install -r requirements.txt
    python3 -I progA.py cert_mr.json.gz     # about 10 seconds; last line: RESULT A VERIFIED ...
    python3 -I progB.py cert_mr.json.gz     # about 25 seconds; last line: RESULT B VERIFIED ...
    sh verify_all.sh python3                # both programs and ten negative controls, about six minutes

Both programs must report 63 blocks, (F2) = 0.947949601926 < 1, (F3) < 0.0044922 < 0.02 and g_* >= 0.0520503.
Every control must be refused by both programs. `data/README.md` describes the files.

## Author, licence, use of AI

Arhan Canli, 22 December 2026. Paper, programs and data: CC BY 4.0, see `LICENSE`.

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction. No human specialist has reviewed the proof yet. Corrections are welcome: please open an issue.
