# The bound in the plane with the constant 1/25, checked in Lean 4

This folder contains a formal proof of the bound in part (d) of Theorem 2.2 of the paper "A uniform spectral gap for the bosonic Moore-Read
parent Hamiltonian", with the smaller constant 1/25 in place of 0.05205.

For every number N of bosons, every total degree M and every state psi with these numbers,

    <psi|H^2|psi>  >=  (1/25) <psi|H|psi>,      H = sum_p T_p^dagger T_p.

In particular H has no eigenvalue in (0, 1/25). H is written in the occupation numbers of the states z^m:

* a state is a real polynomial in variables x_0, x_1, ...; the variable x_m stands for one boson in the state z^m;
* different monomials are orthogonal, and x_0^(k_0) x_1^(k_1) ... has squared norm prod_i (i!)^(k_i) k_i!;
* a_i = i! d/dx_i, and T_p = (6 3^p p!)^(-1/2) sum_(i+j+k=p) p!/(i! j! k!) a_i a_j a_k.

The unit of energy is the energy of three bosons in contact, as in the paper.

**Not checked in Lean:**

* that H is the sum of the projectors P_ijk of Section 2.3 of the paper, and so the three-body contact interaction; this is shown in the text;
* the results on the sphere, parts (a) to (c) of the theorem, the constant 1/20 and the certificates for every flux;
* the constant 0.05205;
* the step from polynomials to the whole space of N particles. It is short: for fixed N, H is bounded and is a direct sum of finite matrices.

The formal proof uses the planar certificate in `../data`, but averages over the centre of mass instead of rotations and geometric weights
instead of Poisson weights; this gives the smaller constant. Section 14 of the paper describes the steps.

## Where to begin

`src/MRFinal.lean` has the theorems `plane_gap` and `plane_no_eigenvalue`. In them `HK M` is H on states of degree at most M (`HK_ext`: the
cut-off M is no restriction), `ipP` is the inner product, `IsHomogeneous N` says that psi has N bosons, and `WtP psi M` that it has the total degree M.
The definitions are in `src/MRPlane.lean`, `src/MRObs.lean` (`cw`, `Lad.Cx`), `src/MRCtr.lean` (`WtP`) and `src/MRHsq.lean` (`HK`).
`statements.txt` shows them all, with the statements and the axioms.

The folder `Sanity` tests the statement, from the definitions:

* `HK_x3`: three bosons in the state z^0 have energy 1;
* `HK_u43`, `gap_above_eight_ninths_false`: a state of four bosons has energy 8/9, so the inequality with any constant above 8/9 is false;
* `HK_mr4`, `mr4_ne`: the Moore-Read state of four bosons has energy zero and is not zero;
* `gap_all`, `gap_complex`: the inequality for every finite superposition of states, also with complex coefficients u + i v.

What follows `:= by` is proof and need not be read. Lean checks that the proofs prove the statements. That the statements say what the words
above say has to be checked by a reader.

## Files

| file | content |
|---|---|
| `src/` | the argument, 30 files |
| `generated/` | 139 files with the data of the certificate and the finite checks, written by the programs in `generators/` |
| `generators/` | these programs; `sh generators/regenerate.sh python3` writes the 139 files anew from `../data` and compares them byte by byte, in about two minutes (needs `python-flint` and `mpmath`) |
| `Sanity/`, `Statements.lean`, `statements.txt` | see above; `statements.txt` is the output of `Statements.lean` |
| `Control.lean` | two statements with one number of the certificate changed; Lean must refuse both |
| `order.txt` | the 169 files in the order in which they are compiled, with their folder and their need of memory |
| `build.sh`, `recheck.sh` | see below |
| `replayed.txt` | the files that `leanchecker` has accepted so far |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | the versions |

The programs in `generators/` need not be trusted. All that they write is data, or a theorem that Lean checks. A wrong number could only make a file fail.

## How to compile

Lean 4.35.0 and Mathlib v4.35.0, commit `56a005855ea17e0b0958f73ec801ae140b0a1679` (fixed in `lean-toolchain` and `lake-manifest.json`).

With [elan](https://github.com/leanprover/elan) installed, in a new terminal and in this folder:

    lake exe cache get        # downloads the compiled Mathlib, several GB
    sh build.sh               # compiles the files, compares the output with statements.txt, runs the control; last line: DONE

If you already have a Lean project with exactly this Mathlib, `sh build.sh PATH_TO_THE_PROJECT` uses it and writes nothing there. The script can be
stopped and started again. `lake build` also compiles the files, but several at a time and without the memory limits, the comparison and the control.

**Time and memory.** On a laptop (Apple M5 Pro) with other programs running, the files took 1.4 hours of processor time, one after the other.
The largest file needs 3.9 GB. Files that import all of Mathlib need less than that, but Lean counts the 5 GB of memory-mapped files of Mathlib
against its own limit: with a limit of 4600 MB they stop at random. The script therefore gives them 7500 MB and one thread, and the other
files 4600 MB and two threads; `LEAN_OPTS` changes this. The compiler prints warnings about style; they do not matter.

## Axioms

`statements.txt` ends with the axioms. For the theorem it says

    'MooreReadGap.Cert.plane_gap' depends on axioms: [propext, Classical.choice, Quot.sound]

These are the three standard axioms of Lean and Mathlib. There is no `sorry` and no `native_decide`: the finite checks are evaluated by the kernel
(`decide +kernel`).

## What has been done to check the files

The proof was rebuilt from the sources in an empty folder, and read, by an AI system that had not written it. The files in `generated/` are identical to
the ones compiled there. In `src/` only comments have been changed since, and the headers with the licence have been added.

As a second pass over the compiled files, `leanchecker`, a program that comes with Lean, has the kernel check every declaration once more. So far this has been done for 33 of the 169 files, and all of these were accepted; the other files, among them the last steps of the argument, have been checked by the kernel once, when they were compiled. The list is in `replayed.txt`. To do it yourself:

    sh recheck.sh             # after build.sh; with PATH_TO_THE_PROJECT as above

An earlier Lean formalisation of a uniform gap, for bosons with a two-body contact interaction on the square torus, is due to spqlife,
https://doi.org/10.5281/zenodo.25147274 (13 December 2026). We have read its description only.

## Author, licence, use of AI

Arhan Canli. The files of this folder are under the Apache License 2.0, see `LICENSE`; this holds also for the files in `generated/`, which have no header of their own.
The Lean files were written by AI systems under the author's direction, and the internal check was made by another AI system, which also wrote the three files in `Sanity`. No human specialist has reviewed them.
