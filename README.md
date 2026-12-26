# Semiperimeter runs

**Lean 4.37.0 · [A385812](https://oeis.org/A385812) · [A386525](https://oeis.org/A386525) · [Proof guide](Proof.md)**

Among integer-sided rectangles of area $n$, let $P(n)$ be the smallest
sum of the two sides. How often does this minimum decrease when the
area grows by one? How long can it keep decreasing?

These Lean proofs address the conjectures attributed to Lai and Reinfeld
about [the minimum semiperimeter sequence](https://oeis.org/A063655).

| Formal target | Result | Lean declaration |
| --- | --- | --- |
| [A385812](https://lefttosolve.com/p/oeis-a385812) | The positive indices of strict drops have natural density $1/2$, contain arbitrarily long consecutive blocks and contain no squares. | [`OMA.S_oeis_a385812.main`](A385812.lean) |
| [A386525](https://lefttosolve.com/p/oeis-a386525) | For every length there is a positive starting index of that many strictly decreasing terms. | [`OMA.S_oeis_a386525.main`](Bridge.lean) |

The second question counts terms. The block statement in the first
counts drops. [`runs_iff_blocks`](Bridge.lean) relates the two conventions.
Both proofs use [the same three modules](A385812) and the
[affine product law](https://github.com/Vulkin-prog/affine-elliott-lean/blob/0ab1014590b54c25ad1ccee5bb29ad43281ac785/ElliottSolution.lean).
The proof of A386525 uses the shared lemmas directly.
[Proof.md](Proof.md) explains the estimates and the final counting argument.

**Verification scope.** Both targets compiled locally in the pinned
independent project. Neither has a verdict from the Left to Solve
Lean 4.33.1 single-file checker. This release makes no claim of
platform acceptance, peer review or priority.

## What was checked

| Target | Reachable declarations | Unsafe declarations | Reports |
| --- | ---: | ---: | --- |
| A385812 | 260,690 | 0 | [Axioms](verification/A385812/axioms.txt) · [Traversal](verification/A385812/inspection.txt) |
| A386525 | 260,652 | 0 | [Axioms](verification/A386525/axioms.txt) · [Traversal](verification/A386525/inspection.txt) |

Both final theorems use exactly `propext`, `Classical.choice` and
`Quot.sound`. The imports supply a proof of `LR.Separate` through
`AffineElliott.Registration.separate`. The declaration `New.grh` occurs
in the inspected dependency graph as a proved upstream result.
[Three additional checks](verification/Conjuncts.lean) project the
individual conclusions of A385812.

The reference statements are text fixtures, outside the import graph.
Compare [A385812](https://github.com/lefttosolve2/open-math-agents/blob/5e425372612818831d8d644e6e1cb194b56f3072/statements/oeis-a385812.lean)
and [A386525](https://github.com/lefttosolve2/open-math-agents/blob/e968926c1fa1ed38b3777caa08125004b086b9e6/statements/oeis-a386525.lean)
with [the stored inputs](verification/targets). The open statements in
these fixtures are replaced by proofs in the Lean sources.

For this release, the local modules and projection checks were recompiled
in a fresh output directory using previously built upstream dependencies.
All 4,519 module source hashes in [the build list](verification/modules.tsv)
were checked. Each dependency traversal was rerun. The two uncompressed
declaration lists matched the earlier SHA-256 digests byte for byte.
The traversals inspect types and proof bodies through Lean's environment.
They use the same Lean kernel as the compilation.

## Reproduce the checks

From the repository root, start with an offline consistency check using
Python 3.9 or later. It checks the file hashes, target texts, local sources
and saved dependency lists. Run the Lean steps below to verify the proofs.

```sh
python3 -B verification/check.py
```

Use Lean through Elan with [the pinned toolchain](lean-toolchain) and
[Lake manifest](lake-manifest.json). The dependency revisions include
[Affine Elliott](https://github.com/Vulkin-prog/affine-elliott-lean/tree/0ab1014590b54c25ad1ccee5bb29ad43281ac785)
and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a).
Fetching dependencies requires a network connection. Allow substantial disk,
time and memory for the 4,513 upstream source modules in the build list.

```sh
lean --version
lake exe cache get Mathlib
python3 -B verification/check.py --upstream .lake/packages/AffineElliott
lake build A385812 Bridge Audit437
lake env lean -j1 Audit437.lean
lake env lean -j1 verification/Conjuncts.lean
lake env lean -j1 Bridge.lean
```

To inspect each compiled theorem, choose new output paths for the TSV files.

```sh
lake env lean -j1 -M20480 --run verification/InspectA385812.lean A385812 OMA.S_oeis_a385812.main declarations385812.tsv
lake env lean -j1 -M20480 --run verification/InspectA386525.lean Bridge OMA.S_oeis_a386525.main declarations386525.tsv
```

For a serial rebuild after fetching the pinned dependencies and Mathlib cache,
run the following **instead of** the build and inspection commands. Use a
fresh checkout with no previous `.lake/reproduction/lib`. This route checks
Git revisions, builds the listed modules one by one and compares the
reachable declaration sets to the included evidence.

```sh
python3 -B verification/rebuild.py --build
```

## Sources and citation

Please cite the [versioned release](https://github.com/wzwzwz9394/semiperimeter-runs/releases/tag/v1.0.0)
using [CITATION.cff](CITATION.cff) and credit the upstream work.
See [NOTICE](NOTICE) for the problem authors, OEIS sources, formalization
credits and dependency licenses. New code is released under
[Apache-2.0](LICENSE).
