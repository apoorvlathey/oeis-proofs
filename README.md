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
