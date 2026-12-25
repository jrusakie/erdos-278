# Erdős 278 · exact coverage and witnesses

This is a local review package. The proof of the maximum takes a finite set of positive natural moduli to an arithmetic answer and integer labels. The minimum theorem allows an arbitrary finite index type. See [NOTICE](NOTICE) for contributions, source attributions and terms. No publication or new verdict is implied.

For the two answers alone see [the standalone proof](../demo/Proof278.lean) and [its instructions](../demo/README.md). It can be checked in one elaboration with the same Mathlib. The full protocol below covers the extensions and audits.

## Read the proof before running it

Start with [the join](lean/Frontier/Arithmetic.lean), [deletion](lean/Frontier/Prune.lean), [the tree](lean/Frontier/Tree.lean) and [the invariant](lean/Frontier/Correct.lean). The root has a lower bound for holes and a single placement attaining it. [Maximum.lean](lean/Frontier/Maximum.lean) translates this to the greatest attainable natural density. The canonical plan sorts the subtype of the input in decreasing order, accumulating the smallest rows first.

| Question or additional check | Entry point |
| --- | --- |
| Arithmetic answer, universal theorem and labels | `Erdos278.erdos_278.parts.i.answer`, `Erdos278.erdos_278.parts.i`, `Erdos278.residues`, `Erdos278.erdos_278_witness`, `Erdos278.residues_reduced` |
| Count and bound on any valid plan | `Frontier.certificate` |
| Limits and common-residue minimum | [Statement.lean](lean/Frontier/Statement.lean), [Minimum.lean](lean/Frontier/Minimum.lean), `Erdos278.erdos_278_min` |
| Small-label and two numerical alternatives | `Erdos278.sparse_maximum`, `Erdos278.ray_maximum`, `Erdos278.frequency_maximum` and the corresponding `_witness` results |
| Reoptimizing the exterior | `Frontier.Supports.join`, `Frontier.Packing.exact_sets`, `Frontier.Menu.physical`, `Frontier.Menu.must` |
| Direct product rule and separation | [Abundant/Answer.lean](lean/Frontier/Abundant/Answer.lean), [Scale/Separation.lean](lean/Frontier/Scale/Separation.lean) |
| Column algorithm and length | [Peel/Answer.lean](lean/Frontier/Peel/Answer.lean), `Erdos278.column_maximum`, `column_witness` and `column_bound` |
| Sharp growth of the number of values | [Range/Optimal.lean](lean/Frontier/Range/Optimal.lean), `Frontier.Range.optimal` |
| Prefix comparison and common extensions | [Conflict/Restore.lean](lean/Frontier/Conflict/Restore.lean), [Six/Family.lean](lean/Frontier/Six/Family.lean) |
| Terminal comparisons and maximum by bags | [Sieve/Output.lean](lean/Frontier/Sieve/Output.lean), [Bags/Answer.lean](lean/Frontier/Bags/Answer.lean), `Erdos278.bag_maximum`, `bag_witness` and `bag_bound` |
| Exact separator test and table equality | [Paths/Key.lean](lean/Frontier/Paths/Key.lean), [Paths/Rows.lean](lean/Frontier/Paths/Rows.lean) |
| Reduction of maximum cut on any simple graph | [Cuts/Core.lean](lean/Frontier/Cuts/Core.lean), [Cuts/Input.lean](lean/Frontier/Cuts/Input.lean) |
| Agreement with the earlier radix answer | [Legacy.lean](checks/Legacy.lean) only with `--legacy` |

The basic integer tree and witness are executable Lean definitions. The real quotient uses `noncomputable`. The ray, frequency, column and bag developments also use classical finite sets and an unspecified ordering for `Finset.toList`. For example, [pick](lean/Frontier/Backtrack/Permute.lean) reads one element from an explicit finite candidate list, and [select](lean/Frontier/Frequency/Find.lean) applies that operation after eliminating and filtering. Every admitted choice is proved adequate. These later formalizations verify finite mathematical algorithms. They are not offered as directly executable Lean binaries. The Python examples are separate implementations.

The [main declaration index](checks/main.roots) and [legacy index](checks/legacy.roots) give fully qualified name, exported kind, module and source line. A dot in a module name denotes a subdirectory. [Frontier.lean](lean/Frontier.lean) is the umbrella import. The small direct examples and the unbounded structural statements have different scopes. Running the examples never substitutes for the proofs.

## Try it in seconds

From the directory containing this file, use Python 3.10 or later. These examples use the standard library. The labels of two optimal outputs can differ.

```sh
python3 -B examples/frontier.py 2 6 10 --tree '[0,[1,2]]'
python3 -B examples/short.py 2 6 10
python3 -B examples/frontier.py 3 4 6 8 12 18
python3 -B examples/frontier.py 3 4 6 8 9 12 18 24 36 --append-period 72 --tree '[[[1,3],[5,7]],[[[0,2],[4,6]],8]]' --trace
python3 -B examples/anchors.py 10 22 21 39 51 600018 600114
python3 -B examples/review.py
```

The first two give 8 holes in 30, with labels `0 1 1`. The period-72 tests give 10 and 1 holes. `--append-period` uses the exact single-multiple rule for the last row. The seven-row example gives 3,958,256,089,028,380 holes in 5,106,223,151,099,070. The last command prints the independent test report, checked against [expected.json](examples/expected.json) by the verifier. These Python programs implement mathematics independently of Lean. They can be expensive on large interfaces. The direct formula in `anchors.py` has hypotheses which the program checks.

## Additional exact calculations

Use zero-based indices for rows and vertices. These commands exercise the later results. The weighted example maximizes a sum of densities with one common placement. The default query in `columns.py` is just the original problem.

```sh
python3 -B examples/columns.py 2 6 10 --menu
python3 -B examples/columns.py 2 6 10 --samples '[[[0,1],"1/3"],[[1,2],1]]'
python3 -B examples/prefixes.py 4 12 --split 2 --left '[0,0]' --right '[0,1]' --target '[0,1]'
python3 -B examples/bags.py 6 10 14 18 --paths
python3 -B examples/bags.py 3 4 6 8 12 18 --paths --trace
python3 -B examples/cuts.py 5 '[[0,1],[1,2],[0,2],[2,3],[3,4]]'
```

Expected results are 22 of 30 with three minimal graphs, weighted score 22/45, two empty keys with a valid substitution but a failed fixed-suffix test, 239 of 630, 62 of 72, and a cut of four edges. The last command requires smaller endpoint first and no duplicate edges. Only this small illustration of the reduction is limited to six vertices.

* `columns.py` uses shared digits, discards repeated or dominated graphs and permits an explicit `--cutoff`. `prefixes.py` uses the residual list, computes the two keys and tries to reconstruct a substitute for the target input.
* `bags.py` works with active row alphabets, suppresses repeats and uses a fill heuristic. `--order` accepts a JSON array of all row indices. `--paths` enables the simple-path comparison at joins. Reconstruction repeats a finer test. The uniform bound proved in Lean counts the larger lists before deduplication. No computation of an optimal elimination order is assumed.
* All are small exact demonstrations. A work limit reached before termination gives no answer. Larger inputs may have very large state sets. The limits in the scripts are separate from the theorems.

## Rebuild and replay

Use Git, Python 3.10+, Lean and Lake through elan, on a case-sensitive or case-preserving filesystem. The recorded complete run used Python 3.12.16 and Git 2.56.0. No Python packages are needed for verification. Run the following in a terminal from the package root. The path after `--work` must be **new** and outside this package. The verifier creates the work directory. Do not copy previous object files into it or run `lake update`. Use a short path, with space for two or more Mathlib installations if using all options. On macOS APFS the verifier tries copy-on-write clones for the two package caches. Elsewhere cached trees may require full copies.

**Proof only**, with network retrieval of pinned dependencies if no cache is supplied.

```sh
python3 -B verify.py --work ../fresh278
```

**Full suite**, with public source retrieval if the relevant caches are absent.

```sh
python3 -B verify.py --work ../fresh278-all --legacy github --nanoda --cross
```

The first command requires Lean 4.34.1. `--cross` also requires Lean 4.36.0. `--nanoda` additionally requires Rust and Cargo, with a working native linker. The tested versions of both Rust tools were 1.100.1. The checks use one Lean thread and build the Rust checker with one Cargo job. Keep enough free memory for the empty-kernel replay. Do not run these commands concurrently.

**Full suite with the same cache layout as the recorded run.** Supply the paths below as environment variables. The script always builds the candidate project in a new directory. No previous candidate object is used.

```sh
python3 -B verify.py --work ../fresh278-cached \
  --packages "$MAIN_PACKAGES" \
  --legacy "$OLD_LEAN" \
  --nanoda --checker-cache "$CHECKER_REPOS" \
  --cross --fc-packages "$FC_PACKAGES"
```

* `MAIN_PACKAGES` is a complete `.lake/packages` tree for [the main manifest](lean/lake-manifest.json), nine clean Git source checkouts and their matching dependency objects.
* `OLD_LEAN` is the `lean` directory of [the exact earlier revision](https://github.com/jrusakie/erdos-278/tree/cb4b2f8711f63874ebcec43d283d5d67a4368ec8). The verifier takes only the twelve pinned source files and adds the packaged bridge. The earlier sources are not bundled. Without this option the preceding formula is absent throughout.
* `CHECKER_REPOS` contains local Git repositories named `lean4export` and `nanoda_lib` with the commits below. The checker build needs the Cargo dependencies from its lockfile. For offline use prepopulate the Cargo cache and set `CARGO_NET_OFFLINE=true`.
* `FC_PACKAGES` is the separate `.lake/packages` tree for [the compatibility manifest](compat/lake-manifest.json), eleven clean Git checkouts with matching objects. It includes the pinned Formal Conjectures repository.

The recorded run used these caches and local original sources. The other command forms describe the supported options. A cold download from public remotes was not the basis for the reported result. Without package caches the verifier fetches the individual commits, runs `lake exe cache get` in each relevant project and checks for source and manifest drift. It assumes the release service, compiler installations, dependencies, operating system and local executables are trustworthy. There is no claim of a bootstrap from raw compiler source or of byte-identical logs.

## Pins and scope

| Component | Version or Git commit |
| --- | --- |
| Lean 4.34.1, Lake 5.0.0-src | `5045d0056413266e57c625dcd7c365b10e377c52` |
| Mathlib 4.34.1 | `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Lean 4.36.0, Lake 5.0.0-src | `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Mathlib for the upstream comparison | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| Google DeepMind Formal Conjectures | `5f2098d5aa4410777edbbc2d49b5b8671eec7835` |
| Earlier formula | `cb4b2f8711f63874ebcec43d283d5d67a4368ec8` |
| [lean4export](https://github.com/leanprover/lean4export) | `076e8e57707e813375e8f9da8bf989799ace9680` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib) | `7aa17cf6d5aca6a298db935f5a317076db2d1e25` |

The [input index](INPUTS.sha256) covers 556 inputs including the driver, both manifests, all project sources, check templates, specification, examples and inventories. Its SHA-256 is `1fd47f616a41272d89d868dcfbe9d55d1db04de0cf54b4a619f951b238a544fd`. The enclosing archive inventory covers this readme, the notice and the input index separately. A digest check establishes identity relative to a trusted copy of the digest.

The optional upstream comparison reuses eleven core modules in a fresh project with two namespace substitutions. Only `Cross.lean` imports the original statements containing placeholders. This consumer checks the predicates, answer type and question types by definitional equality with the upstream declarations. The open answer is a function parameter in the comparison. A second consumer imports only the candidate minimum module and checks the axioms of the renamed main theorems. No assertion is made that all extended results were ported to 4.36.0.

In the main project [Interface.lean](lean/Interface.lean) is a downstream consumer. [bridge.py](checks/bridge.py) regenerates it from a [pinned Apache-2.0 snapshot](spec/278.lean.txt) without the open declarations or their proofs. In addition to comparing the types, it checks formulas and executable label definitions. The exact upstream file digest is in [NOTICE](NOTICE).


## What constitutes a pass

Require a zero process exit, the final `LOCAL CHECKS PASSED` line with the intended options, and `receipt.json` in the work directory. Check its `inputs_sha256` as well as `comparison`, `export` and `upstream`. An omitted option is reported as null. Read `logs/` there. A successful Lake progress line alone says little about the remaining checks.

1. The input set and every hash are checked. [ledger.py](checks/ledger.py) checks the source inventory against its two pinned lists, the imports reachable from the build targets and a separate list of decisive declarations. The project is built into a new workspace. The exact project module and object sets must agree. For this version expect 524 modules with 3,467 named roots, or 537 with 3,569 if using the earlier comparison. Lake also counts dependency jobs.
2. [controls.py](checks/controls.py) asks Lean for each root's transitive axioms in a separate consumer. Only `propext`, `Classical.choice` and `Quot.sound` may occur. The exact sets are in `logs/axioms.json`. The driver requires a complete nonempty response with one report per name, and checks that an additional postulate, a missing name, empty output, a dropped entry and duplicated output are caught.
3. Forty-seven changed questions or formulas must lose definitional equality at the expected declaration. These checks cover, among others, the set, the limiting range, the minimum inequality, numerical answers, witness definitions, branch counts, both orders of prefix selection, the bit inequalities, reverse repair, the path key and cut recovery. The checker rejects timeouts and truncated diagnostics. A type mismatch after replacing 80 by 79 says nothing about whether a stronger numerical theorem could hold. The intentional failures live only in consumers. Expected nonzero subprocess statuses for `Changed.lean` and `Absent.lean` are checked together with the diagnostics. `Untrusted.lean` must elaborate and be rejected by the axiom check.
4. `leanchecker -v` replays exactly the listed modules. Then [Fresh.lean.txt](checks/Fresh.lean.txt) replays the full reachable kernel environment from an empty one, including math dependencies and generated declarations needed by the roots. It rejects unsafe or partial dependencies, limits axioms and checks 52 matching theorem copies against 52 copies with the same proofs and type `False`. A second traversal of the graph in Python reconciles all names and axiom sets, and checks selected required and forbidden dependency paths. In particular neither the value nor its witnesses are allowed to call the target extremum. See `logs/closure.json` and `logs/graph/`. On the full build 181 named checks include tests of the exact project dependencies of the arithmetic rules. A reference to the library order predicate in the bag calculation has to go through the two specific instance edges in CRT side proofs for nonzero prime powers. These dependencies remain in the replay.
5. With `--nanoda`, [independent.py](checks/independent.py) fetches both pinned tools into new repositories, changes only the exporter's Lean toolchain file from 4.34.0 to 4.34.1, builds it with Lake and builds Nanoda with `cargo build --release --locked -j 1`. It exports all roots in format 3.1.0, matches every declaration name and kind to the independently traversed graph and uses a separate Rust type checker with the same three permitted axioms. The checker must accept the full export and display 254 specified theorem types. In a separate file the main maximum theorem's type is redirected to `False` with its proof unchanged. The associated definitional-equality failure in the checker is required. See `logs/inventory.json`, `logs/nanoda.log`, `logs/nanoda-types.txt` and `logs/mutated.log`.
6. With `--cross` the 4.36.0 comparison above runs in a separate directory. Check `logs/fc/`. The main and cross projects never link the two Lean versions together. The work receipt is written only after a final data-integrity check.

The empty replay uses Lean's own kernel. Nanoda is a different implementation on translated expressions. Matching name and kind inventories and detecting an altered theorem do not prove the exporter faithful on every expression. The checks do not certify the bibliography, the runtime estimates, the Python programs, a human reading or a site verdict. External programs and mutable local caches should be reviewed before use.

## Additional examples

Two extra Lean programs are outside the build targets. After a successful basic run in `../fresh278`, use the compiled workspace. The larger one illustrates a seven-cell interface with a very large period. The mathematical value has its own proof in the main project.

```sh
here="$PWD"
cd ../fresh278/proof
lake env lean "$here/examples/Layers.lean"
lake env lean --run "$here/examples/Large.lean"
```

The manuscript sources can be typeset independently with Tectonic. Typesetting has no role in the Lean check.

