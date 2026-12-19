# Verification guide

Start in `A347205/`. The files use Lean 4.19.0 with Mathlib v4.19.0 and Python 3.9 or later. The numerical checks need only the standard library.

## Read the statements

The names below use the namespace `Weighted`. The four unconditional coefficient theorems are in [Four.lean](../lean/Weighted/Four.lean). Their only argument is the natural number $n$. The upper limit in Lean is `Finset.range (2^n)`, which includes zero and excludes $2^n$.

| Theorem | Target | Independent specification |
| --- | --- | --- |
| `sum_21` | A006318 at $n$ | Large Schröder first-return recurrence |
| `sum_22` | A115197 at $n$ | Ordered self-convolution of the two-color excursion sequence |
| `sum_31` | A108524 at $n+1$ | Ordered trees by generator count with zero constant coefficient |
| `sum_33` | A116867 at $n$ | Ordered self-convolution of the three-color excursion sequence |

`initial` verifies the four initial answers at indices 0, 0, 1 and 0. The theorem `four` accepts any integer-valued implementation of Kurkov's recurrence. The natural-valued version `four_nat` casts the sums to integers.

[Characterizations.lean](../lean/Weighted/Characterizations.lean) states the result without relying on the target names. In `from_recurrences`, the binary functions and the targets are separate inputs satisfying independent recurrences. The file supplies witnesses in `targets_exist` and proves uniqueness using the recurrence lemmas and [Trees.lean](../lean/Weighted/Trees.lean).

## Follow the proof

- [Binary.lean](../lean/Weighted/Binary.lean) verifies the largest binary valuation on positive inputs, the subtraction bound and the unique binary function. The positive-even rule never applies at zero.
- [Series.lean](../lean/Weighted/Series.lean) and [Fixed.lean](../lean/Weighted/Fixed.lean) construct the ring of integer coefficient sequences with the Cauchy product. They prove the shift, vanishing, cancellation and fixed-point lemmas.
- [Telescope.lean](../lean/Weighted/Telescope.lean) proves the word argument of Section 3 by evaluating each auxiliary polynomial at a series. `Telescope.symmetric_formula` works for any solution of the auxiliary equation. `Telescope.exists_G` supplies one and `Telescope.sum_swap` proves symmetry for every pair of integer parameters. This file imports only Binary and Fixed.
- [Kernel.lean](../lean/Weighted/Kernel.lean) proves the column identity of Section 5 by coefficient vanishing. [Symmetry.lean](../lean/Weighted/Symmetry.lean) gives the symmetric formula, existence and uniqueness of the auxiliary series, and symmetry. The two proofs share the arithmetic and formal series infrastructure.
- [Catalan.lean](../lean/Weighted/Catalan.lean), [Trees.lean](../lean/Weighted/Trees.lean) and [Special.lean](../lean/Weighted/Special.lean) supply the coefficient definitions, the tree characterization and the specializations. The tree recurrence at size $m$ takes the coefficient in $x+xP$ and adds the coefficients in $P^j$ for $2\le j\le m$. It yields the same sequence as the quadratic equation with constant term zero.

The four coefficient theorems use the column proof. Lean verifies the independent word argument for the joint series separately. The concrete path and tree interpretations, the extension to arbitrary commutative rings, the bivariate kernel substitution and the historical identifications are written arguments in [the paper](../paper.pdf).

## Rebuild Lean

Use an existing Lean 4.19.0 installation with its `lean` executable on PATH and a prebuilt Mathlib v4.19.0 with dependencies. The [toolchain](../lean/lean-toolchain) and [Lake configuration](../lean/lakefile.toml) specify the versions. The tested direct build requires no downloads. Set `MATHLIB` to the absolute path of the prepared Mathlib directory. On macOS or Linux run

```sh
export LEAN_PATH="$MATHLIB/.lake/build/lib/lean"
for package in "$MATHLIB"/.lake/packages/*; do
  export LEAN_PATH="$LEAN_PATH:$package/.lake/build/lib/lean"
done
python3 -I verification/verify.py
```

The [driver](verify.py) expects trusted prebuilt dependencies of the stated version. It checks the Lean version and copies only the listed project sources to a new temporary directory. It excludes project libraries already on the search path and builds each input in dependency order. The build fails on errors, warnings, missing required reports or axioms outside the allowed set.

[Audit.lean](../lean/Audit.lean) prints selected theorem types and checks axiom dependencies. The recorded [clean build](lean.log) includes SHA-256 digests of all 13 Lean inputs. All 104 axiom reports passed. Their union is `propext`, `Classical.choice` and `Quot.sound`. No custom axioms or admitted proofs are used.

## Run the examples

```sh
python3 -I examples/check.py 2 1 3
python3 -I examples/check.py 3 1 0
python3 -I examples/check.py
python3 -I examples/words.py
```

The first two commands print the eight-word example and the empty word. [check.py](../examples/check.py) compares binary enumeration, direct counting and truncated series for all four pairs through $n=19$. It counts Schröder paths by coordinates, Dyck paths by height with colored rises, and ordered forests by arity and generator count. It also checks the joint series for all 64 integer pairs from $[-3,4]^2$ through $n=12$.

[words.py](../examples/words.py) compares direct binary weights, leftmost adjacent-pair reductions and the historical polynomial normalization for each word of lengths 0 through 10 at those 64 pairs. This catches a parameter reversal that testing the symmetric totals would miss. The [recorded results](examples.log) cover 131,008 word and parameter combinations. These are finite checks. The proofs give the all-index conclusions.

## Rebuild the paper

Use pdfLaTeX with the AMS classes, color and hyperref. To keep build files separate, run

```sh
out=$(mktemp -d)
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory="$out" paper.tex
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory="$out" paper.tex
printf '%s\n' "$out/paper.pdf"
```

The diagram is drawn in the LaTeX source. The recorded checks used Lean 4.19.0 on Linux aarch64, Python 3.12.16 and pdfTeX 1.40.24. PDF bytes can differ across TeX distributions.
