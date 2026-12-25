# Checking the statements, examples and witnesses

## Both answers in one Lean file

[Proof278.lean](Proof278.lean) contains the proof of the first three pages of [the short note](../paper/Review.pdf). The only imports are Mathlib modules. Use Lean and Mathlib 4.34.1. In a workspace with the pinned Mathlib dependencies available, pass the path of this file to `lake env lean`. For example, from a copy of the archive root after providing the matching `.lake/packages` dependency tree in `paquete/lean`, run

```sh
python3 -B demo/compact.py
cd paquete/lean
lake env lean ../../demo/Proof278.lean
```

The first command is optional and needs Python 3.10+. It checks the input manifest, regenerates the statement consumer and compares the standalone file byte for byte with the assembled text. It uses all eleven core modules in dependency order, omits project import lines and moves Mathlib imports to the top. The final comparison excerpt uses just the two question types and the checks of the candidate's formulas. To write the file to standard output use `python3 -B demo/compact.py --emit` from the archive root.

Read [the table](Proof278.lean#L482), [the root invariant](Proof278.lean#L587), [the certificate](Proof278.lean#L809), [the answer and witness](Proof278.lean#L869), [the minimum](Proof278.lean#L1461) and [the agreement checks](Proof278.lean#L1523). Expect exit code zero and eleven axiom reports, with only `propext`, `Classical.choice` and `Quot.sound`. Three warnings name unused binders `A`, `hA` and `hn` in the extracted question types. The [single-library configuration](lean-only.toml) is used as `lakefile.toml` only in the separate minimal archive, where the proof is at the top level.

To verify the extensions, the comparison with the official imported statements and the full replay, follow the [project instructions](../paquete/README.md). No example below is imported by the proof.

## From minimum menus back to labels

Run these commands from the directory containing `demo` and `paquete`. Python 3.9 or later suffices. No third-party packages are needed.

```sh
python3 -B demo/rays.py 2 6 10 --tree '[0,[1,2]]' --trace
python3 -B demo/rays.py 3 6 --trace
python3 -B demo/rays.py --self-test
```

The two outputs are in [example.json](example.json) and [fractional.json](fractional.json). The worked computation in the paper also gives a two-sided certificate for the first one. This program illustrates Theorem 15. It is separate from the Lean proof.

* In `up` the rows are zero-based indices. Each node receives a divisor `d` of its period. At a fork `grid` lists the scaled left choices from the homogeneous inequalities. Duplicate numerical records are removed. Compare `raw` and `survivors` in the same scale. Only the survivors are divided by `K` to obtain the minimum `basis`.
* In `down` each node is reported after answering its request. It first obtains the right labels. The entries of `paint` replace the low letters for `tags` in order. The right entries become `repainted`. The chosen left request and a motion of the parent interface suffice to complete the task. Internal labels may exceed individual moduli, since the low and high digits were recombined in a common period. See `residues` for the final reductions in original row order.
* On 2, 6, 10 both right labels start at zero. One repaint moves them both to 15 modulo 30. Their final reductions are 3 and 5. On 3, 6 the intermediate record 240518168576 is not divisible by the scale 68719476736. Only 206158430208 survives. It yields exactly three holes.
* The lift uses the prime powers of the small shared divisor and modular inverses, including when a prime has further digits in the full period. The program does not loop over the full period except for the ten tiny independent comparisons in `--self-test`. A further test with a 201-digit period uses a direct formula.

The code uses the row-tree parser, CRT step and arithmetic merge in [frontier.py](../paquete/examples/frontier.py). It implements deletion, numerical joins and recovery separately. The test command also compares with the first algorithm. Try reversing the first fork with `--tree '[[1,2],0]'`.

The deliberately small safety limits in `rays.py` include shared divisors at most 3, 24 rows, 96 axes, 1,500 active generators and 20,000 pair crossings. They keep the all-pairs example small. A stopped run gives no bound. These implementation limits impose no restrictions on the mathematical theorems. For larger examples see the first algorithm, the Lean project and the problem-specific reductions in the paper.

## Try the separator test

From the same directory, the [additional examples](../paquete/README.md) include a second way to combine partial solutions. It works with shared rows. The commands below need Python 3.10+.

```sh
python3 -B paquete/examples/bags.py 6 10 14 18 --paths
python3 -B paquete/examples/bags.py 3 4 6 8 12 18 --paths --trace
```

The first gives 239 covered out of 630. Adding the separate triangle optima and subtracting the optimum on the two common rows would give 234. In the second example the answer is 62 out of 72. At a join the numerical search may use path keys. Descent repeats a finer test to make the two assignments literally agree on their shared rows, then undoes the erasures. See [the note, pp. 11–15](../paper/Review.pdf#page=11). Different valid tree orders may return different residues.

## Run the actual public witness in Lean

[ReadAnswer.lean](ReadAnswer.lean) is a small display program importing `Frontier.Maximum`. It reads a set of positive moduli, calls `Frontier.holes` on `Frontier.canonical` and prints `Erdos278.residues` in increasing order of modulus. It prints the exact fraction using the period as denominator. The definitions and proof are in the [verified project](../paquete/lean/Frontier/Maximum.lean). The command-line parser, size check and formatting are outside the kernel proof.

After a basic verification with `--work ../fresh278` from the package root, start the next commands in the directory containing `demo` and `paquete`.

```sh
here="$PWD"
cd fresh278/proof
lake env lean --run "$here/demo/ReadAnswer.lean" 2 6 10
```

Expected output for the public plan follows.

```text
moduli    [2, 6, 10]
residues  [0, 1, 1]
period    30
holes     8
maximum   22/30
```

No arguments means the empty set. Duplicate or nonpositive inputs are rejected. The display program warns about possible table growth above 16 rows or a product of the leaf bounds greater than 4,096 and stops. A first argument `--large` overrides this demonstration limit. It is not a complexity guarantee. Use the Python implementation for experimenting with other tree shapes. No sample run is required for correctness of the theorem.

