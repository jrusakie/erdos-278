# Erdős #278 · Maximum coverage by prescribed residue classes

**Juan Rusakiewicz Serna** · [ORCID](https://orcid.org/0009-0005-3830-8689) · Independent Researcher, Spain

Proposed revision for [review 6jgjjf](https://erdosproblemaday.com/submission/6jgjjf). The new proof gives a computable lower bound on uncovered points for every placement and returns residues attaining equality. It uses no distribution of values. Both questions are formalized in Lean.

- [Start here with pages 1–3 of the short proof](revision/paper/Review.pdf)
- [Single Lean proof](revision/demo/Proof278.lean) · [Minimal project ZIP](descargas/Erdos278-core.zip)
- [Full paper](revision/paper/main.pdf) · [Proof and theorem guide](revision/README.md)
- [Complete review ZIP](descargas/Erdos278-review.zip) · [SHA-256](descargas/SHA256SUMS) · [Reproduction instructions](revision/paquete/README.md)
- [Human and AI contributions, sources and terms](revision/paquete/NOTICE)

The two archives preserve the locally checked review draft, including its original draft labels. Verification was run locally. The older files and workflow outside these two new directories relate to the previous submission.

---

# Erdős problem 278 · Distribution and maximum of covered densities

[Research draft (PDF)](278.pdf) · [LaTeX source](278.tex) · [Main Lean theorems](lean/Erdos278.lean) · [Verification runs](https://github.com/jrusakie/erdos-278/actions/workflows/lean.yml)

**Proposed answer for review.** Given positive moduli, choose one residue class for each. What is the greatest natural density of their union? The first page of the paper gives a formula in the moduli alone. It uses no test of realizability and has no maximization step. The formal theorem quantifies over arbitrary integer residues and uses the ordinary limiting density.

## What the formula counts

Write $L$ for the least common multiple of the moduli, $P$ for their product and $r$ for the length of the list. The polynomial $Z_n(X)$ counts choices modulo each individual modulus. Its coefficient of $X^k$ is the number of tuples covering exactly $k$ positions modulo $L$. In particular,

$$
M(n)=\frac{\deg Z_n}{L}
    =\frac{\lfloor\log_{P+1} Z_n(P+1)\rfloor}{L}.
$$

Equation (2) evaluates the polynomial by assigning an arithmetic weight to every family of nonempty subsets of indices. The weight of simultaneous meetings comes from the least common multiple of products of pair gcds over forests. The proof in Lean uses the equivalent component counts in each prime-power digit.

For $(2,6,10)$, the result is $30(X^{15}+X^{18}+X^{20}+X^{22})$. The maximum is $11/15$, attained by 30 of the 120 residue tuples. The base evaluation can be very large. Sections 3 and 5 give alternative algorithms for the entire distribution and a single optimum.

## How to audit the claims

| Claim | Evidence |
|---|---|
| Largest natural density for arbitrary positive moduli | [`erdos_278_max`](lean/Erdos278.lean), [`answer`](lean/Erdos278.lean), [`maximumFormula`](lean/Erdos278/Maximum.lean) |
| Generating expression and all coefficients | [`period_spectrum`](lean/Erdos278.lean), [expansion](lean/Erdos278/Spectrum.lean), [component count](lean/Erdos278/Incidence.lean), paper §§1–3 |
| Ordinary limit and integer congruences | [Density](lean/Erdos278/Density.lean), [Congruences](lean/Erdos278/Congruences.lean), [Digits](lean/Erdos278/Digits.lean) |
| Deleting pairwise meetings can only increase the size of the union | [Monotone](lean/Erdos278/Monotone.lean), [Span](lean/Erdos278/Span.lean), [Product](lean/Erdos278/Product.lean), [Rank](lean/Erdos278/Rank.lean) |
| Equal residues minimize coverage | [`aligned_le`](lean/Erdos278.lean), another proof of the Rogers–Simpson result |
| Comparison for vector labels, forest index, algorithms and sharp counting bounds | Paper §§2–6, with [independent finite tests](experiments/test_results.py) |

In Lean every residue choice is represented by a full word of length determined by $L$. Every reduced tuple is repeated $L^r/P$ times, so the formal expression uses the radix $L^r+1$. The files follow the proofs from the ground up. There is no import of a conjecture file. The [Formal Conjectures entry](https://github.com/google-deepmind/formal-conjectures/blob/e67fd72ee1f47cc0f1056536be90f642ba124d55/FormalConjectures/ErdosProblems/278.lean) at the cited revision states the minimum question.

## Reproduce the checks

Use Git, Bash, Python 3.11 or later and a working [Lean toolchain manager](https://lean-lang.org/install/). Lean and Mathlib are pinned to 4.34.1. From a new checkout run

```sh
cd lean
lake exe cache get
cd ..
bash verify.sh
python3 -m unittest discover -s experiments -v
```

The script compiles the project, prints theorem statements, checks the axiom lists against `propext`, `Classical.choice` and `Quot.sound`, and asks Lean's kernel to replay the local modules. Run `bash verify.sh --fresh` to replay the transitive dependency closure as well. The [manual GitHub job](.github/workflows/lean.yml) also runs the Lean axiom audit.

The sample programs use only the Python standard library. The first two commands evaluate the same result via Boolean transforms and via the scalar expression. The last recovers attaining residues.

```sh
python3 experiments/spectrum.py 2 6 10
python3 experiments/spectrum.py --direct 2 6 10
python3 experiments/optimizer.py 6 10 14 15 21 22 26 33 35 39
```

Use small inputs for the first two commands. The transformed version uses space exponential in the number of noncoprime pairs. The direct version can use very large rational numbers. The optimizer returns $229/429$ for the ten-modulus example. Section 7 explains the independent check.

## Relation to earlier work

[Onishi](https://github.com/yoshiyoyoyo44/erdos278) gives graph optimization, a dynamic program, witness recovery and a Lean formalization. [Schroeder](https://michaelschroeder.ai/research/Erdos278/companion) gives local states, special formulas, algorithms and hardness results. [Cambie](https://arxiv.org/abs/2508.18270) explains the balancing and complexity obstructions. The contributions proposed here are the distribution formula, comparison under arbitrary inclusion of attainable meeting graphs, and sharp bounds on the number of minimal graphs. The paper derives an algorithm using $\exp(O(r^{3/2}\sqrt{\log r})) b^{O(1)}$ bit operations. The lower bound concerns graph counts. No lower bound on the running time of all algorithms is claimed.

Juan Rusakiewicz Serna, December 2026. OpenAI Codex (GPT-6) developed and wrote the arguments, Lean formalization, tests and paper under the author's direction. This is AI-assisted research awaiting external mathematical review. Refer to [CITATION.cff](CITATION.cff) and identify the revision when citing the draft.
