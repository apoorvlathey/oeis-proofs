# OEIS proofs

## A007549 · Increasing rooted block graphs

**[A Combinatorial Proof of Kurkov's Binary Recurrence for Increasing Rooted Block Graphs](A007549/paper.pdf)**

Apoorv Lathey · 19 December 2026

[Mikhail Kurkov's July 2024 conjecture](https://oeis.org/history?seq=A007549) expresses the number of graphs on $n$ vertices as a sum over binary words of length $n-2$. Each word describes a whole family of graphs. Its set bits specify the block maxima other than the largest vertex.

- Read the [short proof with an example](A007549/proof.md) or the [paper source](A007549/paper.tex).
- Inspect the [graph definitions](A007549/lean/Kurkov/Standard.lean) and [main Lean theorems](A007549/lean/Kurkov/GraphTheorem.lean).
- Follow the [verification instructions](A007549/verification/README.md) to rebuild the proof or run the [independent examples](A007549/examples/check.py).

For example, `python3 -I A007549/examples/check.py 2` returns `5`. These are the five graphs on four vertices whose block maxima are exactly 3 and 4.

The formalization covers the direct graph argument, individual summands and polynomial refinement. The further interpretations, weighted coefficients and stability proof in the paper are written arguments.

### AI assistance

Apoorv Lathey selected the problem and supplied an initial AI-assisted polynomial argument. OpenAI Codex developed the direct proof and extensions, searched related literature, wrote the Lean and Python code, ran the checks and drafted the text. Additional Codex runs reviewed the arguments.

The [OEIS entry](https://oeis.org/A007549) and [entry history](https://oeis.org/history?seq=A007549) are the sources for the problem and attribution. References to earlier mathematical work appear in the paper.

## A347205 · Weighted binary sums

**[Four Weighted Binary Sums of Mikhail Kurkov](A347205/paper.pdf)**

Apoorv Lathey · 19 December 2026

[Mikhail Kurkov's September 2021 conjectures](https://oeis.org/history?seq=A347205&start=60) assign a weight to each binary word. Summing the weights over all words of length $n$ gives four familiar sequences. A single generating function explains why swapping the two parameters preserves the total.

| Weights | Sum at length $n$ | Interpretation |
| --- | --- | --- |
| $(2,1)$ | [A006318](https://oeis.org/A006318) at $n$ | Large Schröder paths |
| $(2,2)$ | [A115197](https://oeis.org/A115197) at $n$ | Pairs of Dyck paths with two colors for rises above ground |
| $(3,1)$ | [A108524](https://oeis.org/A108524) at $n+1$ | Ordered rooted trees by leaves plus unary vertices |
| $(3,3)$ | [A116867](https://oeis.org/A116867) at $n$ | Pairs of Dyck paths with three colors for rises above ground |

- Read the [proof with a worked example](A347205/proof.md) or the [paper source](A347205/paper.tex).
- Inspect the [four Lean theorems](A347205/lean/Weighted/Four.lean) and [independent target recurrences](A347205/lean/Weighted/Characterizations.lean).
- Follow the [verification instructions](A347205/verification/README.md) or run the [examples](A347205/examples/check.py).

For example, `python3 -I A347205/examples/check.py 2 1 3` lists eight words. The word `110` weighs 5 and the sum is 22. Lean verifies two derivations of the joint series for integer weights and all four coefficient identities. The interpretations by paths and trees are proved in the paper.

The [OEIS entry](https://oeis.org/A347205) gives the problem. Section 6 explains the relation to the exclusion process, including the earlier weighted enumeration by [Blythe and Evans](https://arxiv.org/abs/0706.1678).

### AI assistance

Apoorv Lathey selected the four conjectures. OpenAI Codex and parallel AI agents developed and checked the arguments, researched prior work, wrote and tested the Lean and Python code, and prepared the text and diagram.
