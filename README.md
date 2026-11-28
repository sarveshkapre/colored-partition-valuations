# Odd parts of binary partitions and valuations of four-ary partitions

This branch contains the Lean proofs for Sarvesh Kapre’s preprint on Conjectures 6.5 and 6.6 of Maciej Ulas and Błażej Żmija. The release includes the manuscript, the comparison with the printed statements, and reproducibility data. [Preprint](https://sarveshkapre.com/papers/colored-partition-valuations/) · [Research archive v1.0.1](https://github.com/sarveshkapre/colored-partition-valuations/releases/tag/v1.0.1) · [Technical article](https://sarveshkapre.com/blogs/colored-partition-valuations/)

For an integer count, remove its largest power of two and subtract one from the resulting odd integer. The two-adic valuation of that difference measures the position of the next nonzero binary digit. At 1023 colors, each valuation from twelve onward occurs at arbitrarily large indices. For four-ary partitions the parameters giving unbounded base-four valuation are precisely the positive integers congruent to six modulo eight. Other positive parameters have automatic valuation sequences.

## Compared declarations

The six declarations appear in [Challenge.lean](Challenge.lean) with their definitions. The counting recurrences are included directly in the challenge. All its imports come from the pinned Mathlib. [Solution.lean](Solution.lean) imports the proofs developed for the preprint.

| Declaration | Mathematical content |
| --- | --- |
| `OddPart.from_product` | Identifies the binary count at every index below the next omitted part size with its coefficient in the finite Euler product, including the extra geometric factor. |
| `OddPart.exact_values_recur` | For every integer valuation at least twelve and every index threshold, a positive index beyond that threshold has the specified odd-part valuation. The underlying count there has two-adic valuation eleven. |
| `Publication.finite_witnesses` | Gives the same recurrent finite values when a zero odd-part difference has infinite valuation, as in Conjecture 6.5. |
| `BaseFour.S_from_Euler_product` | Identifies the four-ary count with a finite product coefficient for every index smaller than the first omitted part size. |
| `BaseFour.four_dvd_iff` | For a positive color parameter, the count is divisible by the k-th power of four exactly when k does not exceed its stated base-four valuation. |
| `BaseFour.conjecture_6_6` | Establishes unboundedness in the exceptional class, automaticity in the other positive classes, the two shifted recurrences with their initial values, the exact power-of-two parameter formula at positive indices, and the parameter identities of part (6). |

The further results on signed parameters, varying binary parameters and Problem 6.7 are proved in writing in the preprint. The author directed the investigation and verification. OpenAI Codex and ChatGPT contributed to the arguments, formalization, computations and manuscript. The [research process](https://github.com/sarveshkapre/colored-partition-valuations/blob/v1.0.1/RESEARCH_PROCESS.md) documents their roles and the available measurements.

## Build

Run `lake build` in this directory with the toolchain in [lean-toolchain](lean-toolchain). The lockfile pins Mathlib and its transitive dependencies. `lake env lean AuditAxioms.lean` lists the axioms of the principal claims. [comparator.json](comparator.json) names the six targets. Their six deliberate proof placeholders occur exclusively in the challenge. The solutions depend on the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

The original proof code in this snapshot uses the [MIT license](LICENSE). The linked manuscript and the materials in the release retain their [respective rights](https://github.com/sarveshkapre/colored-partition-valuations/blob/v1.0.1/RIGHTS.md). Mathlib and the other dependencies retain their upstream licenses.
