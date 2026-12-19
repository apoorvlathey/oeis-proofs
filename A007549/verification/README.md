# Verification guide

All commands below start in `A007549/` unless the block changes directory.

## Read the formal statement

[Standard.lean](../lean/Kurkov/Standard.lean) defines `Kurkov.Graph.Increasing` without insertion histories. The root has label 0 in Lean and label 1 in the paper. An adjacency row stores the neighbors of smaller label, with rows outside the vertex set forced empty. This determines one representation per labelled graph. [Distances.lean](../lean/Kurkov/Distances.lean) defines shortest walks. The label condition means that on an edge from the smaller label to the larger one, distance from the root never decreases. Equal depths are allowed.

[Uncut.lean](../lean/Kurkov/Uncut.lean) tests connectivity using two colors. If an induced graph is disconnected, coloring one component differently supplies a nonconstant coloring that agrees across every edge. Conversely, agreement on edges forces agreement along each path. Testing all single deletions, including deletion of a vertex outside the set, covers the original set as well. A standard block is a maximal such set with at least two members.

The following declarations use the prefix `Kurkov.Graph.`.

| Declaration | Meaning |
| --- | --- |
| [`increasing_iff_good`](../lean/Kurkov/Standard.lean) | The distance and block definition agrees with the lower-neighbor test for all positive orders. |
| [`standardBlock_iff`](../lean/Kurkov/Standard.lean) | Maximal nonseparable sets of size at least two coincide with the corresponding maximal cliques. |
| [`build_injective` and `build_surjective`](../lean/Kurkov/Encoding.lean) | An admissible adjacency matrix has a unique insertion history. |
| [`graphEquiv`](../lean/Kurkov/GraphTheorem.lean) | Explicit equivalence of the finite history type and graphs satisfying `Increasing`. Its inverse uses classical choice. |
| [`maxima` and `fiber`](../lean/Kurkov/GraphTheorem.lean) | For $0\le j<2^m$, $b(j)$ counts graphs with exactly the prescribed maxima. Bit $k$ refers to Lean vertex $k+1$, or label $k+2$ in the paper. |
| [`blocks_of_mask`](../lean/Kurkov/GraphTheorem.lean) | The block count equals one plus the Hamming weight of the $m$-bit word. |
| [`kurkov_original`](../lean/Kurkov/GraphTheorem.lean) | The graph count is one at order one, and equals the required sum for every larger order and any natural-number sequence satisfying the literal recurrence. |
| [`polynomial`](../lean/Kurkov/Identification.lean) | The sum of monomials over the concrete graphs on $m+2$ vertices is $xP_m(x)$. |

[Binary.lean](../lean/Kurkov/Binary.lean) proves existence and uniqueness of the summands by strong recursion. [Fibers.lean](../lean/Kurkov/Fibers.lean) counts the insertion histories with each prescribed word. [Flip.lean](../lean/Kurkov/Flip.lean) proves the bit-flipping sum for arbitrary natural weights. [Growth.lean](../lean/Kurkov/Growth.lean) uses `Q m` for the paper's $Q_{m+1}$. The graph statements concern positive orders only.

The alternative maximum statistic, leaf interpretation, multivariate identities, stability and single-coefficient algorithm in Sections 4 and 5 have written proofs. The program tests some of those statements on finite cases.

## Rebuild Lean

Use Lean and Mathlib v4.19.0, as pinned in [lean-toolchain](../lean/lean-toolchain) and [lakefile.toml](../lean/lakefile.toml). Python 3.10 or later is sufficient. With Elan, Lake and Git installed, these conventional setup commands fetch dependencies from public servers.

```sh
cd lean
lake update
lake exe cache get Mathlib.Data.Nat.Log Mathlib.Data.Nat.Bitwise \
  Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Data.Finset.Max \
  Mathlib.Data.Finset.Powerset Mathlib.Data.Fintype.BigOperators \
  Mathlib.SetTheory.Cardinal.Finite Mathlib.Algebra.Polynomial.Derivative \
  Mathlib.Tactic.Ring
lake env python3 -I ../verification/verify.py
```

For a prepared offline environment with `lean` on the executable search path and `LEAN_PATH` pointing to the compiled Mathlib and dependency roots, use `python3 -I verification/verify.py` from `A007549/`. The [recorded run](lean.log) used this direct method with prepared binary dependencies in a network-disabled container. The dependency downloads are separate from the replay.

[verify.py](verify.py) copies only the project sources and configuration to a temporary directory. It works offline. The printed SHA-256 digests identify the exact inputs. The script compiles into a fresh output directory, checks the project import order and fails on warnings, errors or an unexpected axiom report.

- [DirectAudit.lean](../lean/DirectAudit.lean) checks the principal statements and 55 axiom reports before any project polynomial module is built.
- [Audit.lean](../lean/Audit.lean) checks the polynomial refinement and 15 more reports.
- The 26 compiled files include both audits. The only axioms reported are `propext`, `Classical.choice` and `Quot.sound`, with some declarations using a subset.

For interactive work, `lake build` in `lean/` builds the library. Run `lake env lean DirectAudit.lean` and `lake env lean Audit.lean` to display the statements and axioms separately.

## Check finite examples

```sh
python3 -I examples/check.py
python3 -I examples/check.py 14
```

The second command computes $b(14)=154$ directly. For an $m$-bit argument, `single` uses $O(m^2)$ arithmetic operations and $O(m)$ integer slots. Integer sizes affect actual running time. With no arguments, the [script](../examples/check.py) runs the following checks using only Python's standard library.

- Screen all 33,866 labelled simple graphs on two through six vertices by adjacency, shortest-path distances and vertex deletion. Compare both maximum statistics with the literal binary recurrence.
- Compare full coefficient rows and totals through 21 vertices against the [A078341 recurrence](https://oeis.org/A078341). Check the first nine terms against [A007549](https://oeis.org/A007549).
- For every word through length 12, compare the squarefree product, weighted recurrence and single-index computation for the graph weights and for prefixes of one nonmonotone weight list containing a zero.

The [example transcript](examples.log) records the results. Enumeration fixes the root at the smallest vertex, as required by increasing labels.

## Rebuild the paper

Use pdfLaTeX with `amsart`, `amsmath`, `amssymb` and `hyperref`. The supplied PDF was typeset with pdfTeX 1.40.24. Two passes resolve references.

```sh
pdflatex -no-shell-escape -halt-on-error paper.tex
pdflatex -no-shell-escape -halt-on-error paper.tex
```
