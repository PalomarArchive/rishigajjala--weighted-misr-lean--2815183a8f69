# A (2 + ε)-approximation for maximum weight independent set of rectangles

**Rishikesh Gajjala, Rajiv Raman and Saurabh Ray**

Lean 4 supplement to the manuscript of 12 December 2026, revision 10.

[Read the statements](Challenge.lean) · [Read the proofs](Solution.lean) · [Follow the proof guide](VERIFICATION.md) · [Inspect the project metadata](formalization.yaml)

The input is a finite family of labelled axis-parallel rectangles with real coordinates and nonnegative real weights. Distinct labels may describe the same rectangle. When sharing any point counts as a conflict, the input may include segments and points. When only shared interior points count, rectangles must have positive area. Empty families and zero weights are allowed.

## What the five theorems say

The [comparison file](comparator.json) selects five theorems in the namespace `Article`. The statements specify the values of the integral and fractional optima independently of the algorithms.

| Lean theorem | Mathematical claim |
| --- | --- |
| `modified_table` | For every ε > 0, the modified program returns a packing weighing at least OPT/(2 + ε). The weight cutoff holds with one positive parameter α for every instance at that accuracy. |
| `guillotine_bounds` | Every packing of size s admits a partition into O(1 + log* s) guillotine-separable classes chosen before the weights. The same order bounds the worst-case weight ratio. A unit-weight example for each positive n gives both lower bounds, with factor 1/16. |
| `ordinary_dp` | The original dynamic program optimizes over cuts along sides for interior conflicts, and over strict gaps for closed conflicts. With no ties between an end and a different rectangle's start on the same axis, both rules give the same value. |
| `clique_lp` | The clique LP attains its optimum, the optimum is at most 2¹⁸ OPT, and rounding returns a packing worth at least LP/2¹⁸. |
| `fractional_coloring` | For every rectangle intersection graph there is a fractional coloring of cost at most 2¹⁸ times the clique number. |

Here log* uses base two and stops at one. The ratio is considered only when OPT is positive. The guillotine bound permits cuts along sides even on closed inputs. [A four-rectangle example](Audit/Tie.lean) shows why the separate statement of dynamic programming exactness must specify the cut rule.

## What is checked

[Challenge.lean](Challenge.lean) imports only Mathlib modules. It gives the definitions and statements, with deliberate `sorry` placeholders for five proofs and three algorithm definitions. [Solution.lean](Solution.lean) imports an independent development with the same definitions and supplies the proofs. No proof imports the Challenge. Comparator checks that the statements agree, checks the three named function types and follows the dependencies of the actual proofs and functions.

The three function bodies are supplied by the following modules.

* [`Article.table`](Audit/TwoPlus.lean) uses the [modified table program](Median/Table.lean). It receives ε, the intersection convention and the weighted input. An optimal packing appears only in the comparison. The output must omit any rectangle whose weight is below α times the maximum weight divided by the number of rectangles. [Two separated squares](Audit/CutoffTest.lean) show that an always-exact solver would fail this condition.
* [`Article.dp`](Audit/Slicing.lean) uses the endpoint table for the ordinary guillotine program. The proof compares the weight of its output with the maximum over all packings that admit the specified recursive cuts.
* [`Article.rounded`](Audit/Clique.lean) uses an optimal fractional vector and the [rounding procedure](Rounding/Solution.lean). The proof works for any choice of optimum. The same file relates the clique constraints to the original point constraints.

The output requirements do not uniquely specify implementations. The proof uses classical choice for finite selections and an LP optimum. It assumes no additional axioms beyond `propext`, `Classical.choice` and `Quot.sound`. The [counting results](Audit/Counts.lean) and [rounding bounds](Rounding/Limits.lean) cover specified table updates, search choices, tests and bit lengths. **The manuscript supplies the deterministic tie rules and the full running-time proofs.** The formalization supplies neither an executable solver nor a verification of every predicate evaluation and arithmetic operation.

## Reproducing the checks

Install Lean through Elan. The toolchain and manifest pin Lean and Mathlib to v4.36.0. To read and compile just the statement, use

```sh
lake exe cache get $(awk '/^public import Mathlib\./ {print $3}' Challenge.lean)
lake build Challenge
```

For the proof build, type and axiom checks, and fresh kernel replay, use

```sh
lake exe cache get $(cat mathlib-modules.txt)
sh verify.sh
```

On Linux with Bubblewrap and user namespaces available, run the comparison from the same directory.

```sh
lake comparator --config comparator.json
```

The eight placeholder warnings in the Challenge are intentional. The solution and its dependencies have no proof holes. [CHECKED.txt](CHECKED.txt) and [Audit/CHECKED.txt](Audit/CHECKED.txt) record the two sets of declaration checks. [VERIFICATION.md](VERIFICATION.md) maps the paper to the modules and describes the precise scope of the counts.

## Sources and credit

The [earlier Lean 4.33.0 supplement](https://github.com/rishigajjala/weighted-misr-lean/tree/8bae6e56e2a377efef8d37adb7ab24d487b815b8) is the revision cited in the manuscript. This version ports the proofs and adds the separate comparison, an independent set of definitions for the paper, and checks of both cut rules. The unit-weight lower bound uses the construction in [Gajjala, Raman and Ray](https://arxiv.org/abs/2612.06102v1). The LP proof adapts the label, crossing and allocation arguments of [Zerbib](https://hexagonmath.org/pdf/2612.01301v1) to arbitrary weights. See the [LP guide](LP-notes.md) and [source list](formalization.yaml) for the individual contributions. This deposit makes no claim about priority.

OpenAI’s ChatGPT was used to develop the proofs and prepare the manuscript. OpenAI’s Codex assisted with the Lean development, the statement audit and the migration. The audit proves implications from the existing formal proofs. The project metadata describes the review and its limits.

The Lean source in this repository is distributed under the [MIT License](LICENSE).
