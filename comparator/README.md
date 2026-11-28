# Comparing the statements

The six targets in [comparator.json](comparator.json) include the binary Euler product, recurrence of exact valuations, the published extended-valuation convention, the base-four Euler product, the divisibility meaning of the four-adic valuation and the six-part theorem. In [Challenge.lean](Challenge.lean) the definitions and quantifiers can be read together. Each target has one deliberate proof placeholder. [Solution.lean](Solution.lean) imports the proved modules. The proof development has no such placeholders.

The challenge and solution both import the library of power series, the basic counting recurrences and the pinned standard library. The challenge restates the valuation conventions, Euler-product bridges, automaton, recurrences and final claims. Comparator checks matching declarations and definitions within that boundary, including all nested definitions it compares, and checks the solution with Lean's kernel. The [crosswalk to the published conjectures](../audit/statement-and-proof-audit.md) explains why these statements model the source. Nanoda separately checks actual exported proofs. The [reference comparison](../evidence/statement-comparison.log) records the observed output.

After the ordinary [build](../README.md), with the pinned `leanexport` on PATH, run the following commands starting at the supplement root. They use a new temporary directory and leave the two uncompressed proof exports there for inspection. The pinned Lean release includes `lake comparator`. On Linux the normal invocation uses its supported sandbox and requires its sandboxing utility.

```sh
export PATH="$(cd lean && lean --print-prefix)/bin:$PATH"
compare_dir="$(mktemp -d)"
(cd lean && lake env python3 -B ../comparator/export_inputs.py "$compare_dir/inputs")
(cd "$compare_dir/inputs" && lake comparator --config comparator.json \
  --challenge-from-export challenge.ndjson --solution-from-export solution.ndjson)
```

The exported files include the built-in primitives required by this version of Comparator. They can be regenerated from the sources, so the supplement distributes the two small modules and the export script. The standalone Nanoda certificate covers 24 proof declarations and their dependencies and is already included.
