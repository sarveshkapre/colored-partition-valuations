# Odd parts of binary partitions and valuations of four-ary partitions

**Sarvesh Kapre · Independent Researcher · November 2026**

Preprint, version 1.0.1. [Paper and previous editions](https://sarveshkapre.com/papers/colored-partition-valuations/) · [Read PDF](https://sarveshkapre.com/papers/colored-partition-valuations/colored-partition-valuations.pdf) · [Technical article](https://sarveshkapre.com/blogs/colored-partition-valuations/) · [BibTeX](CITATION.bib)

The supplement includes an [offline copy of the paper](manuscript/main.pdf), the [original conjectures in facsimile](audit/published-statements.pdf), and the [theorem-by-theorem audit](audit/statement-and-proof-audit.md). The questions originate in Ulas and Żmija, *The Ramanujan Journal* **55** (2021), 623–660, pp. 658–659. [Published article](https://doi.org/10.1007/s11139-020-00256-z)

| Question | Result | Verification |
|---|---|---|
| Conjecture 6.5 | False. At the fixed color count 1023, every finite value of the odd-part valuation from 12 onward occurs infinitely often. Index 34 gives 13 and index 418 gives 12. | Lean proves the general lifting induction and the connection to the partition product. |
| Conjecture 6.6 | For positive color counts, all six assertions hold. Exactly the colors congruent to 6 modulo 8 give an unbounded base-four valuation. The paper specifies every other two-adic valuation and a six-state automaton. The printed formula in (5) requires positive index. | Lean proves each part, including unboundedness for every exceptional color and automaticity in all the other classes. |
| Further binary result | Infinitely many color counts of the prescribed form violate the proposed numerical bound. | Written proof by weighted Thue–Morse sums. |
| Problem 6.7 | The base-four classification also decides boundedness and binary automaticity. For other prime-power bases the paper gives an explicit formula in a stated range of colors. | Positive base-four valuation formulas are formal. Their binary-automaton consequence and the general prime-power theorem are written proofs. The full general classification remains open. |
| Signed interpretation | The paper treats negative exponents separately, using absolute values and an infinite valuation for a zero coefficient. | Written proof. |

At base two the theorem controls the distance to the **next** nonzero digit after the first. Ulas and Żmija had already located the first nonzero digit. At base four the exceptional class explains why some parameter choices admit a finite description of *all* valuations and others exceed every bound. The [literature audit](audit/literature-and-priority.md) records prior work, accessible sources and unresolved priority, especially the full text of Żmija (2023).

## How to reproduce

Start in a fresh Git clone or a newly extracted copy of the release archive. Verify package contents before creating build files. The checker skips the clone's own Git metadata. The four calculation programs require only Python 3.10 or newer. Use normal Python execution without optimization.

```sh
python3 -B tools/check_manifest.py
python3 -B checks/verify_6_5.py
python3 -B checks/verify_6_6.py
python3 -B checks/certificates.py
python3 -B checks/log_derivative.py
```

For Lean, provision the pinned Lean 4.36.0 toolchain, its `lake` command and a supported native compiler toolchain. With Elan installed, the pin is selected when running in `lean/`. All Mathlib and package sources needed for this target are supplied. Allow several GiB of working space. The reference run used eight Lean threads for building and one for replay. There is no package-fetch or Mathlib-cache step.

```sh
python3 -B tools/prepare.py
export PATH="$(cd lean && lean --print-prefix)/bin:$PATH"
(cd lean && LEAN_NUM_THREADS=8 lake --no-cache build Resolutions)
python3 -B tools/audit_axioms.py
python3 -B tools/replay.py
```

The last command replays all 21 local modules with `leanchecker`, then exports 24 selected declarations and their transitive proof dependencies to the independent Rust kernel Nanoda. It requires `leanexport` (or `lean4export`) and `nanoda_bin` on PATH. The reference versions and upstream sources are in [dependencies](dependencies/README.md). Use `python3 -B tools/replay.py --lean-only` for just the Lean-kernel phase.

The gzip certificate also permits external checking on a machine with Python and Nanoda and no Lean installation. It contains the actual exported terms, including the transitive standard-library proofs used by the 24 declarations. The commands below inspect the theorem names and permitted axioms, replay the terms, and optionally regenerate them from a built project.

```sh
python3 -B tools/inspect_terms.py
python3 -B tools/term_certificate.py
python3 -B tools/term_certificate.py --export-to regenerated.ndjson.gz
```

The paper builds with pdfLaTeX from the five files in `manuscript/`. Reproduction uses three passes in a temporary directory and disables shell escape. The helper reports a byte comparison; compatible TeX revisions can differ in PDF encoding. With the reference pdfTeX/TeX Live distribution, use `--exact` to enforce byte identity.

```sh
python3 -B tools/build_paper.py --output rebuilt.pdf
```

## Where to look in the supplement

- [Research process](RESEARCH_PROCESS.md) documents target selection, selected prompts, unsuccessful routes, mathematical discoveries, and the available timing and cost records.
- [Machine-readable formalization metadata](formalization.yaml) maps the main claims to declarations. [Challenge and solution](comparator/README.md) reproduce the comparison of six statement targets.
- [Formal statement and proof audit](audit/statement-and-proof-audit.md) maps each conjecture part to a file and theorem, including shifts and the value at zero.
- [Binary formal theorem](lean/UlasZmijaConjecture65.lean) and [source-convention bridge](lean/ReviewBridge.lean) give the fixed-parameter disproof. [Base-four formal theorem](lean/UlasZmijaConjecture66.lean) gathers the six assertions.
- [Run records](evidence/README.md) give the clean source build, kernel results, axiom reports and integer checks.
- [Finite certificates](checks/certificates.json) include the literal Euler-product counts, polynomial rows and exceptional base-four witnesses. [Regeneration code](checks/certificates.py) compares every stored field.
- [Dependency manifest](dependencies/upstream-lock.json), [proof sources](lean/modules.txt), [BibTeX citation](CITATION.bib), [software and manuscript rights](RIGHTS.md), and [machine-readable citation](CITATION.cff).

**Suggested citation.** Sarvesh Kapre (2026). *Odd parts of binary partitions and valuations of four-ary partitions*. Preprint, version 1.0.1. [Author website](https://sarveshkapre.com) · [ORCID](https://orcid.org/0009-0002-9326-9895)

The [first release (v1.0)](https://github.com/sarveshkapre/colored-partition-valuations/releases/tag/v1.0) contains the manuscript and proof supplement. The [revised release (v1.0.1)](https://github.com/sarveshkapre/colored-partition-valuations/releases/tag/v1.0.1) consolidates the manuscript declarations.

Sarvesh Kapre is employed by OpenAI and conducted this research in a personal capacity. OpenAI ChatGPT and OpenAI Codex contributed substantially to mathematical discovery, proof development, Lean formalization, computations, literature review and manuscript preparation. The published questions and their previously established cases are credited to Ulas and Żmija. The scope of the literature comparison is documented in the audit.

OpenAI Codex and ChatGPT were used for the AI-assisted work. The formal proofs and integer calculations were checked on local computing resources. The available records do not itemize inference usage or cost for this project.
