# The Hall ratio conjecture

For every real number $C$, there is a finite graph $G$ whose fractional chromatic number exceeds $C$ times its Hall ratio. For every finite graph, including the empty graph, the Hall ratio is at most the fractional chromatic number.

[Challenge.lean](Challenge.lean) contains the four upstream definitions and all three theorem statements with deliberate `sorry` placeholders. [Solution.lean](Solution.lean) imports the original proofs. Comparator checks the solution against the challenge under `propext`, `Classical.choice`, and `Quot.sound`. The source revision is `f606af160664c5a10952e9a957b100a1cd45bbeb` of Formal Conjectures.

## Proof

For the lower bound on the fractional chromatic number, assign each vertex of an induced subgraph weight equal to the reciprocal of its independence number. Every independent set has total vertex weight at most one. Summing the covering inequalities of a fractional colouring against these vertex weights gives the desired bound.

For the counterexample, use the graph on length-`n` words over a pentagon, with adjacency determined by the first digit at which two words differ. It has `5ⁿ` vertices, and each independent set has at most `2ⁿ` vertices. For a subset of independence number `t`, its cardinality is at most both `(5/2)ⁿ t` and `(9/4)ⁿ t²`. The second estimate follows by splitting the words according to their first digit. The capacities of any two compatible fibres add to at most `t`.

Take a complete join of copies of these graphs at `k` different word lengths. The multiplicities give each length the same contribution `K` to a fractional-colouring lower bound, so the fractional chromatic number is at least `kK`. Space the lengths far enough apart that, for each possible independence number `t`, at most one length contributes more than `Kt/k` vertices to a subset. This gives a Hall ratio of at most `2K`. Choosing `k > 2 max(C, 1)` proves the strict inequality.

## Verify

Run `lake build`, followed by `lake env leanchecker Solution`. On Linux with bubblewrap, `bash scripts/verify-comparator.sh` runs Comparator with Lean, NanoDa, and con-ron. To compare source bytes, run `python3 scripts/check-upstream.py /path/to/formal-conjectures` against a checkout containing the pinned revision.

## Development & Verification
- **Production:** Under human maintainer direction (`Eonwoo Yoo`), the AI coding agent (`OpenAI Codex`) drafted the original Lean 4 proof modules and packaging from the cited mathematical sources and pinned upstream statements.
- **Self-assessment:** The maintainer (`Eonwoo Yoo`) audited statement and definition fidelity, Mathlib-only source originality, `0 sorry` outside `Challenge.lean`, standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and independent verification via `lake build`, `leanchecker`, and Palomar Comparator (Lean, NanoDa, and con-ron). No independent human domain-expert mathematical referee has reviewed the proof.
