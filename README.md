# Lead-pattern potentials and exact values of merging networks: M(5, 7) = 18, in Lean

This repository contains a Lean 4 proof that uses only Lean's core library and shows that `M(5, 7) = 18` (for general
networks on natural-number inputs; see below), one of the ten values of Theorem 1.1 of the paper *Lead-pattern
potentials and exact values of merging networks*, version 5
([doi:10.5281/zenodo.23756850](https://doi.org/10.5281/zenodo.23756850); concept DOI of all versions
[10.5281/zenodo.23719452](https://doi.org/10.5281/zenodo.23719452)). In this proof Lean's kernel itself evaluates the
certificate check of the lower bound. The paper describes its Lean development as proving the thirteen values of Table 1
(the ten of Theorem 1.1 and three values of `M(4, 4k + 2)`) with certificate checks run as compiled code
(`native_decide`); in that development `M(5, 7) = 18` also follows from the parity part of Theorem 7.6, whose
kernel-only proof took about 32 CPU hours. The same development also contains the kernel-only certificate proof used
here, which the development's README describes and the paper does not.

A comparator network on the lines `0, …, a + b − 1` merges `(a, b)` if it sorts every input whose first `a` entries and
whose last `b` entries are each nondecreasing; `M(a, b)` is the least number of comparators of such a network, and
Batcher's odd-even merge has `C(a, b)` comparators, with `C(5, 7) = 18`. According to the paper's Table 2, `M(5, 7)` was
listed as open, with the bounds 17 and 18, in the table of Morohashi and Iwata (2004), as extended in Morohashi's 2009
thesis.

The compared theorem is `LTP.KernelCerts.M_5_7`: `MinMergeGen 5 7 18`, that is, some general network merges `(5, 7)`
with 18 comparators and no general network that merges `(5, 7)` has fewer. In a general network a comparator may put the
minimum on either of its lines, and the inputs and outputs may be placed on the lines in any order; by
`LTP.minMerge_iff_gen` (proved in `LTP/General.lean` and checked by the kernel; its statement is not compared) the least
size of a general merging network on natural-number inputs equals that of a standard one, which is the paper's `M(5, 7)`
by the 0-1 principle for merging (a standard argument outside Lean; `LTP/ZeroOne.lean` proves, for natural numbers, the
direction from 0-1 inputs to all inputs).

The statement carries no hypotheses, and Lean's kernel checks the proof, which uses only Lean's three standard axioms.
The paper is a preprint and has not been peer reviewed. The Lean proofs were written with the help of generative AI
tools (publicly available models). The author is responsible for the statement in `Challenge.lean` and for its
correspondence with the paper.

## Main statement

`Challenge.lean` copies verbatim the definitions that the statement uses, and also the standard comparators and networks
of `LTP/Defs.lean` (`Comparator`, `Network`, `Comparator.apply`, `Network.eval`, `Merges`), which the statement does not
use and which `lake comparator` therefore does not check, since it compares only the statement and the definitions that
the statement uses; `Challenge.lean` states the theorem with `sorry`. `Solution.lean` imports the theorem's proof, and
`comparator.json` names the theorem.

| Lean | paper | file |
|---|---|---|
| `LTP.KernelCerts.M_5_7` | Theorem 1.1, `M(5, 7) = 18`, for general networks (inputs in ℕ) through the reduction of Section 9 | `LTP/KernelCerts/M57.lean` |

The definitions (in `Challenge.lean`):

- from `LTP/Defs.lean`: `Comparator m`, a pair `lo < hi < m` of lines (the Lean docstrings say "channels"); `Network
  m`, a list of comparators (its size is its length); `Comparator.apply`, which puts the minimum of the two values on
  `lo` and the maximum on `hi`; `Network.eval`, which applies the comparators, in order, to a vector `ℕ → ℕ`; `Sorted`
  and `TwoChain`; and `Merges a b N`, which says that `N` sorts every input made of two nondecreasing chains of lengths
  `a` and `b`;
- from `LTP/General.lean`: permutations of the lines (`Perm`), general comparators and networks (`GComparator`,
  `GNetwork`), `GComparator.apply` (the minimum on `p`, the maximum on `q`), `GNetwork.eval`, `GMerges a b σ ρ N` (the
  inputs on the lines given by `σ`, the sorted outputs on the lines given by `ρ`), and `MinMergeGen a b s`, which says
  that `s` is the least size of a general merging network.

## Proof outline

The proof follows the structure of the paper's proof. The lower bound comes from the disjoint certificate of `M(5, 7)`
listed in the paper's Table 1 (the certificate's weights are in the supplement's file `certs/cert_M5_7.tsv`, from which
`LTP/KernelCerts/D_M5_7/Data.lean` was generated). The certificate is a lead-pattern potential with denominator
`D = 16,777,217` and `Φ = 301,989,889`, so that `Φ/D = 17.999998…` and every `(5, 7)`-merging network has at least 18
comparators. The potential of the line patterns (the weights divided by the denominator) rises by at most one per
comparator when the defect of the weights is at most the denominator on every incomparable pair of staircases without a
common carried step (the inequality in the proof of Theorem 3.2 with Lemma 3.3, for merging sets; `lower_bound_disjoint`
in `LTP/Disjoint.lean`). The kernel checks this condition for the certificate's weights, stored as search trees
(`LTP/Kernel/WTree.lean`), and does so in 464 theorems of at most 15,000 candidate pairs `(f, g)` each
(`LTP/KernelCerts/D_M5_7/S000.lean`, …, `S020.lean`); `LTP/KernelCerts/D_M5_7.lean` assembles these theorems with the
checker of `LTP/Kernel/Check.lean` and the soundness lemmas of `LTP/Kernel/Sound.lean` (`merge_lower`). The upper bound
is Batcher's network. The kernel checks it on the grid inputs (`LTP/Upper.lean`, `upper_5_7`), and
`merges_of_mergesGridL` (`LTP/Batcher.lean`) extends this check to all two-chain inputs of natural numbers by the 0-1
principle for merging (`LTP/ZeroOne.lean`). A general network becomes a standard one of the same size by relabelling the
lines and untangling (`LTP/General.lean`).

## Trust base

Lean's kernel in Lean 4 `v4.35.0-rc3` (see `lean-toolchain`; the project has no dependencies), and the statement in
`Challenge.lean` and the definitions that the statement uses. The only `sorry` term is the proof of the theorem in
`Challenge.lean`, and no Lean file of this repository declares an `axiom` or uses `native_decide` or `implemented_by`
outside comments and strings. `Axioms.lean` prints the axioms of the theorem: `propext`, `Classical.choice` and
`Quot.sound`.

## Building

```sh
lake build             # about 14 minutes on 16 CPUs
lake env lean Axioms.lean
```

In a clean build on 16 CPUs (14 min 11 s; this build and the con-ron run below used an earlier version of this
repository whose Lean files differed only in the docstring of `Challenge.lean`, which neither the build nor the con-ron
run involves), the largest process used 3.5 GB, and all processes of the build together peaked at about 14.2 GB (summed
proportional set sizes, which count shared pages once and were sampled every 2 seconds); memory figures here are in
decimal GB. Each of the slice modules `S007.lean`, …, `S020.lean` imports the module seven places before it, so that at
most seven slice modules build at the same time.

## Comparator

`lake comparator` (with `comparator.json`) builds and exports `Challenge` and `Solution`. It checks that the statement
and the definitions that the statement uses are identical in both exports and that only the permitted axioms occur, and
it replays the Solution export through nanoda and Lean's kernel. On 16 CPUs, with the project's modules already built,
it accepted the solution after 1 h 43 min, and its processes peaked at about 5.4 GB, measured as for the clean build
(about 6.2 GB in an earlier run of the same proofs). After Lean's kernel and nanoda, which are the mandatory checkers,
Palomar's verification (pipeline commit `351a8fd`) also replays the export through a third checker, con-ron, with 2
workers and a limit of 30 minutes; if con-ron times out or is stopped for lack of memory, Palomar records a capacity
decline, which is a warning and does not fail the verification. With 2 workers on the export of the Solution's theorem
(in con-ron's default mode, `--verified`), the Lean toolchain's con-ron had not finished on our machine after 45
minutes, when it was stopped; it had used about 9.3 GB. Palomar runs a separately supplied con-ron, which was not tested
here; it is expected to exceed its limit as well, so that the verification would rest on Lean's kernel and nanoda (none
of these steps was tested on Palomar's runners).

## Negative controls

`lake comparator` rejects a Solution in which one of the 464 slice checks (`s_8_200` in
`LTP/KernelCerts/D_M5_7/S015.lean`) is replaced by `sorry` ("Illegal axiom detected: 'sorryAx'"), a Challenge in which
`M_5_7` states 17 instead of 18 ("Challenge and solution theorem statement do not match: 'LTP.KernelCerts.M_5_7'"), and
a Challenge whose copy of `GMerges` requires only the first `a + b − 1` outputs, in the order `ρ`, to be sorted ("Const
does not match between challenge and target 'LTP.GMerges'").

## Provenance

This repository is derived from the Lean sources in version 6 of the paper's Lean record
([doi:10.5281/zenodo.23822163](https://doi.org/10.5281/zenodo.23822163), directory `ltp_lean` of the archive
`ltp_lean_src.tar.gz` inside `ltp_lean_record.tar.gz`); the Lean sources of version 6 are those of version 5
([doi:10.5281/zenodo.23756852](https://doi.org/10.5281/zenodo.23756852)), the version cited by the paper. This
repository contains the import closure of the compared theorem: 38 modules of the record, placed under their module
names, and the new module `LTP/KernelCerts/M57.lean` (below). The record's other modules are left out.

For the Palomar registry:

- every source file taken from the record was ported to Lean's module system: each file starts with a `module` header,
  imports modules with `public import` (the build-order imports below are plain imports) and opens an
  `@[expose] public section`;
- each of the slice modules `LTP/KernelCerts/D_M5_7/S007.lean`, …, `S020.lean` imports the slice module seven
  places before it, for the build order only (above);
- a new module, `LTP/KernelCerts/M57.lean`, holds `M_5_7`, copied from the record's `LTP/KernelCerts/Values.lean`, a
  file that also states `M(4, 10) = 22` from `LTP/KernelCerts/M4_10.lean` (not in this repository);
- nothing else in the proofs changed;
- `lakefile.toml` no longer sets `precompileModules` and gains the libraries `Challenge` and `Solution`;
  `Challenge.lean`, `Solution.lean`, `comparator.json`, `Axioms.lean`, `formalization.yaml`, `CITATION.cff`,
  `.gitignore`, `.github/workflows/palomar-preflight.yml` and this README were written for this repository, and
  `LICENSE` is the text of the Apache License 2.0.

## Citation and licence

Please cite the paper (T. S. Tomar, *Lead-pattern potentials and exact values of merging networks*, Zenodo,
[doi:10.5281/zenodo.23719452](https://doi.org/10.5281/zenodo.23719452)). The repository is licensed under the Apache
License 2.0 (`LICENSE`), which is also the licence of the Lean record.
