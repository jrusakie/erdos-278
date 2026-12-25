# Erdős 278 · Maximum coverage by prescribed residue classes

**Local review draft, 25 December 2026.** For any finite set of distinct positive moduli, the number of holes in one period has a computable lower bound attained by the residues returned with it. The maximum covered density is one minus that bound divided by the period.

For example, consider 2, 6 and 10. Any pair can be disjoint, but all three would need three different parities. The row of modulus 6 leaves either (2,3) or (3,2) points by parity, and modulus 10 leaves (4,5) or (5,4). The CRT multiplies within each parity. The row of modulus 2 leaves one parity. Its surviving entry must therefore be at least eight. Labels (0,1,1) leave exactly eight points in thirty.

| What to check | Where to start |
| --- | --- |
| Check both answers in a single Lean file | [Proof278.lean](demo/Proof278.lean), [instructions](demo/README.md) |
| General rule, proof of optimality and labels, known minimum | [Short paper, pp. 1–3](paper/Review.pdf), [source](paper/Review.tex) |
| The first failed compression and a repair for period 72 | [Short paper, p. 4](paper/Review.pdf#page=4) |
| Small tables and a stronger product formula on a separate family | [Short paper, pp. 5–8](paper/Review.pdf#page=5) |
| Necessity of the deletion test against fresh distinct moduli | [Full paper, pp. 20–25](paper/main.pdf#page=20), [source](paper/main.tex) |
| Constructing witnesses after numerical elimination | [Full paper, pp. 61–72](paper/main.pdf#page=61) |
| Sharp exponent for the number of different values | [Short paper, p. 10](paper/Review.pdf#page=10), [full proof, pp. 93–95](paper/main.pdf#page=93) |
| Another general algorithm, shared labels and the exact separator invariant | [Short paper, pp. 11–15](paper/Review.pdf#page=11), [full proof, pp. 103–114](paper/main.pdf#page=103) |
| Column search with a bound on the number of trials | [Full paper, pp. 88–92](paper/main.pdf#page=88) |
| Minimal obstructions and the cost of choosing the prefix first | [Full paper, pp. 96–102](paper/main.pdf#page=96) |
| Maximum cut, the reduced graph, and comparison of widths | [Full paper, pp. 115–117](paper/main.pdf#page=115) |
| Background, verification, sources and disclosures | [Full paper, pp. 84–87](paper/main.pdf#page=84), [pp. 118–121](paper/main.pdf#page=118) |
| Proof sources and reproducible verification | [Lean project and instructions](paquete/README.md) |
| Direct evaluation of the public Lean witness and an additional numerical implementation | [Demonstrations](demo/README.md) |

The [previous review](https://erdosproblemaday.com/submission/6jgjjf) asked what explains the maximum beyond recovering it from a distribution. The recurrence discards placements by proving they can be replaced simultaneously in all exterior cells. Theorem 21 gives a direct formula on inputs of length b where the logarithm in base two of the number of different densities approaches b/2 in relative terms. Theorems 26–30 give local optimization with an exact inverse even when the subproblems share rows. No general polynomial time bound or new verdict is claimed.

## The shortest Lean check

In a workspace with the pinned Mathlib 4.34.1 dependencies, run `lake env lean` on [Proof278.lean](demo/Proof278.lean). It imports only Mathlib modules. Its last section checks both statement types and the actual arithmetic answer and labels. It took 9.1 seconds to elaborate in a new workspace with the dependency cache present. Three unused-name warnings come from preserving the extracted binders. The [instructions](demo/README.md) explain how to check the source against the full project. For the further theorems use the full verification below.

## Verify the files and run an example

From this directory with a SHA-256 utility and Python 3.10+ use

```sh
shasum -a 256 -c SHA256SUMS
python3 -B paquete/examples/frontier.py 2 6 10 --tree '[0,[1,2]]' --trace
python3 -B paquete/examples/bags.py 6 10 14 18 --paths
```

On systems with GNU coreutils, `sha256sum -c SHA256SUMS` checks the same inventory. The second calculation covers 239 of 630, whereas adding separate maxima and subtracting the best overlap gives 234. Both Python outputs are illustrative. The Lean proof starts in [Arithmetic](paquete/lean/Frontier/Arithmetic.lean), [Tree](paquete/lean/Frontier/Tree.lean) and [Correct](paquete/lean/Frontier/Correct.lean). The [public maximum](paquete/lean/Frontier/Maximum.lean) and [minimum](paquete/lean/Frontier/Minimum.lean) use those definitions. No example is a premise.

Read the [requirements and options](paquete/README.md) before rebuilding. For a basic replay with the pinned dependencies available, use

```sh
cd paquete
python3 -B verify.py --work ../fresh278
```

The path must be new. A full local run with `--legacy`, `--cross` and `--nanoda` passed using pinned dependency caches. Lean 4.34.1 checked the development. A separate Lean 4.36.0 comparison tested the original Formal Conjectures declarations against the eleven core modules in renamed namespaces. The whole export with the historical comparison included 35,742 declarations. Nanoda accepted it and rejected the altered maximum. The proof does not depend on these comparisons.

The [notice](paquete/NOTICE) identifies prior work, authorship, AI assistance, the reference license and modifications. This draft carries no claim of priority or independent human review. No authority to publish is conveyed.

