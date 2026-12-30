# A uniform spectral gap for the bosonic Moore-Read parent Hamiltonian

Version 3.2, 30 December 2026: references added and corrected; no change of results (see "Changes" below). New in 3.1: the second pass over the compiled Lean files is complete for all 169 files; nothing else has changed. New in version 3: the bound in the plane is also proved in Lean 4, with the smaller constant 1/25 (folder `lean/`, Section 14 of the paper). The theorem, its proof, the certificates and the programs are those of version 2, which extended the bound on the sphere to every flux.

| file | content |
|---|---|
| `moore-read-gap.pdf`, `moore-read-gap.tex` | the paper and its source |
| `all-flux/` | the certificates for the sphere at every flux, two programs that check them, controls, logs and a README of its own |
| `data/` | the certificate for the plane, its two programs, controls, logs and a README of its own (as in version 1) |
| `lean/` | the formal proof in Lean 4 of the bound in the plane with the constant 1/25, and a README of its own (new) |
| `LICENSE` | CC BY 4.0 for the paper, the programs and the data; the folder `lean/` is under the Apache License 2.0, see `lean/LICENSE` |
| `SHA256SUMS` | checksums of all other files in this folder |

## What the paper proves

1. For bosons in the lowest Landau level on a sphere, with a three-body contact interaction normalised so that three particles in contact have energy one, no energy lies strictly between 0 and 1/20. This holds for every magnetic flux Q >= 1 and every number of particles.
2. For every even number N >= 4 of particles at flux N - 2 (filling one) the zero-energy state is unique and is the bosonic Moore-Read state, so every state orthogonal to it costs at least 1/20.
3. In the infinite plane the same Hamiltonian has no energy strictly between 0 and 0.05205, for every number of particles and every angular momentum.
4. For fluxes from 2 to 39 the paper gives a larger constant for each flux, for example 0.8723 at Q = 4 (the numerical value is 0.8727).

The proof reduces these statements to finitely many inequalities between matrices with at most 23 rows and between numbers. For Q = 2 to 39 there is one list for each flux; eight more lists, each for an interval of 1/Q, cover all larger fluxes. Two programs that share no code verify them.

## What has been checked in Lean

Part (d) of Theorem 2.2, the bound in the plane, is also proved in Lean 4 with Mathlib, with the smaller constant 1/25: for every number N of bosons, every total degree M and every state psi with these numbers, <psi|H^2|psi> >= (1/25) <psi|H|psi>, where H = sum_p T_p^dagger T_p is written in the occupation numbers of the states z^m. In particular H has no eigenvalue in (0, 1/25). The theorem uses only the three standard axioms of Lean.

Not checked in Lean: that this H is the sum of the projectors P_ijk of Section 2.3, and so the three-body contact interaction (shown in the text); the results on the sphere, that is parts (a) to (c), the constant 1/20 and the certificates for every flux; the constant 0.05205; the short step from polynomials to the whole space of N particles.

As a second pass over the compiled files, `leanchecker`, a program that comes with Lean, has the kernel check every declaration once more. It has accepted all 169 files.

## Limits

- Bosons only. The fermionic Moore-Read state (filling 1/2 or 5/2) is not covered.
- The contact interaction only. The Coulomb interaction and perturbations of the contact interaction are not covered.
- Topological order on the torus and braiding of quasiholes are not discussed.
- The constant 1/20 is not sharp. Numerical energies of small systems are about ten times larger.
- Larger constants exist by now. On 23 December 2026, one day after version 1 of this paper (22 December 2026, 14:10 UTC), A. Seidel and X. Tang made public a proof for the same Hamiltonian with 2/15 in the plane and on all sufficiently large spheres (the threshold is not given), and a positive constant without a value for all fluxes together (https://github.com/aseidelusa/bosonic-moore-read-gap, https://doi.org/10.5281/zenodo.25578683, arXiv:2612.41373). The explicit constant at every flux is only here. We have not checked their proof.
- The proof has not been reviewed by a human specialist. The programs check the finite inequalities only; that these imply the gap is proved in the text, and this part has to be read. The proof in Lean covers the plane only, with the constant 1/25.
- The method was developed for the Laughlin state by others. Section 1.2 and Table 1 of the paper say what is taken from whom.

## Changes

- Version 3.2, 30 December 2026: the later work of A. Seidel and X. Tang is named and compared; two sentences of the introduction now carry a date. Theorem, proof, constants, certificates, programs and Lean files are unchanged.
- Version 3.1, 23 December 2026: the second pass over the compiled Lean files is complete.
- Version 3, 23 December 2026: the proof in Lean of the bound in the plane.
- Version 2, 23 December 2026: the bound on the sphere for every flux.
- Version 1: 22 December 2026.

## How to verify

Python 3.12 or newer. In this folder:

    shasum -a 256 -c SHA256SUMS                    # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r all-flux/requirements.txt

    sh all-flux/verify_all.sh python3 8            # every flux, with controls: about 45 minutes with 8 processes and five hours with one (estimated)
    sh data/verify_all.sh python3                  # the plane, with controls: about six minutes

    cd all-flux                                    # a quick look: the fluxes 2 to 14
    python3 -I code/verA.py cert/q02_14.json.gz    # about 25 seconds; last line: RESULT A ... VERIFIED
    python3 -I code/verB.py cert/q02_14.json.gz    # about 25 seconds; last line: RESULT B ... VERIFIED

    cd lean && lake exe cache get && sh build.sh   # the proof in Lean: 1.4 hours of processor time or more, see lean/README.md

The first script must end with `RESULT verify_all PASS`. In the second, both programs must report 63 blocks, (F2) = 0.947949601926 < 1, (F3) < 0.0044922 < 0.02 and g_* >= 0.0520503, and every control must be refused.
`all-flux/README.md`, `data/README.md` and `lean/README.md` describe the files.

## Author, licence, use of AI

Arhan Canli. Version 3.2, 30 December 2026; version 3.1: 23 December 2026; version 2: 23 December 2026; version 1: 22 December 2026. Paper, programs and data: CC BY 4.0, see `LICENSE`. Lean files: Apache License 2.0, see `lean/LICENSE`.

The proofs, programs, Lean files and internal checks in this paper were produced by AI systems under the author's direction. No human specialist has reviewed the proof yet. Corrections are welcome: please open an issue.
