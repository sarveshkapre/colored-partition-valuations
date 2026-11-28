# Verification record

The formal files, certificate and proof logs are byte-identical to the archive used for the recorded cold build. The named preprint was typeset separately. The table records the local checks.

| Check | Inputs and outcome |
|---|---|
| [Statement comparison](statement-comparison.log) | Lake Comparator accepted the solution for six targets. The [statement-only challenge](../comparator/Challenge.lean) fixes the goals and shared definitions. The solution imports the proved modules. |
| [Timed checks](verification-timings.txt) | The four integer programs and standalone Nanoda replay were run separately and timed. These measurements cover verification on the reference machine. |
| [Cold Lean build](clean-build.log) | The serialized source package was extracted into an empty directory. Neither the local project nor its nine vendored packages had compiled Lean objects. Lake compiled the target from the included source with its cache disabled. The build completed successfully, 6,496 Lake jobs. The system compiler and standard library came from the pinned toolchain. |
| [Lean kernel replay](kernel-replay.log) | A separate invocation of `leanchecker -v` for each of 20 proof modules and the axiom-audit module, using one thread, completed. The list is in `lean/modules.txt` and `AuditAxioms.lean`. |
| [Separate kernel implementation](kernel-replay.log) | Exported the proof terms of the 24 named statements, including their declaration dependencies. Nanoda 0.4.17, implemented in Rust, accepted **20,141 declarations with zero errors**. Both exporter and checker exit codes were checked. |
| [Standalone replay](certificate-replay.log) | Nanoda separately accepted the compressed [proof-term certificate](proof-terms.ndjson.gz). This run consumes the supplied terms directly and requires no Mathlib build or network services. |
| [Exported theorem names](exported-declarations.log) | An independent parse of the exchange file finds all 24 named targets as theorems with proof values and exactly three axiom declarations. Matching a name alone would not establish its type or its proof; the source crosswalk and independent kernel address those questions. |
| [Axiom reports](axioms.log) | An explicit re-elaboration produced one report for each of the 24 entries in `AuditAxioms.lean`. Every entry uses exactly `propext`, `Classical.choice`, and `Quot.sound`. Hard failure on other axioms was enabled in Nanoda. No admitted proofs, project axioms or native evaluation axioms were found in the project proof chain. |
| [Independent arithmetic](computations.log) | Binary block residues and literal Euler products, 12 finite-difference examples, 32 exceptional base-four seeds, 8,192 direct base-four comparisons, 2,304 prime-power comparisons, seven witnesses divisible by 2^40, and full regeneration of the stored numerical certificates. A separate logarithmic-derivative program reconstructs the complete integer counts at 34 and 418, checks seven products through 160 and samples ten signed parameters. |
| [Typesetting](typesetting.log) | Three pdfLaTeX passes from a clean directory, with shell escape disabled. The final cross-references resolve and the reference toolchain reproduces the shipped PDF byte-for-byte. Pages and the original-statement facsimile were rendered for visual review. |

The Lean build log retains 61 compiler/linter warnings, including old theorem names, module-system style, and unused or redundant tactics. None is an admitted theorem. The axiom reports and external proof-term checks cover the resulting mathematical objects. The log is complete, including warnings and native command status as recorded by Lake.

## Hosted verification

On 28 November 2026, Palomar verified six theorem statements against a challenge that imports Mathlib. The independent con-ron kernel accepted 18,839 declarations in verified mode. Both the registry-operated verification and the earlier repository preflight used the same [proof snapshot](https://github.com/sarveshkapre/colored-partition-valuations/tree/9816efc09456c1509a23c3d6b5f33614a143c949). Both mechanical reports passed with zero warnings or errors.

| Mechanical report | SHA-256 of the report JSON |
|---|---|
| [Palomar verification](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/46167900217) | `7f8e6f4981a1a3d5ea5cebfc8373707fd9a963426412e122618050319ada6578` |
| [Repository preflight](https://github.com/sarveshkapre/colored-partition-valuations/actions/runs/46131666077) | `64cc1ab1507816c802c3359aa7639321a4539142d499ca5607fbd5a97f534951` |

## Reproduction details

- Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`; Lake 5.0.0-src+611c117. Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. [All upstream revisions](../dependencies/upstream-lock.json).
- Proof export uses exchange format 3.1.0. Nanoda allows only the three standard axioms listed above. [Configuration](../tools/nanoda.json). The SHA-256 of the supplied gzip certificate is `531cf8894208de0f80ab3b2008879ce683c1fceee87340b9f3946efedad200e0`. Equivalent exports from other tool versions can differ bytewise.
- The reference paper was built with pdfTeX 1.40.29, TeX Live 2026. The local build used the TinyTeX-1 release 2026.11; its input archive had SHA-256 `9416a257c4caea2f82351fa2f89252b8bd75dceeb0ce6e442d25530b1922a02d`. The reproducible timestamp is fixed by the paper builder.
- [Statement audit](../audit/statement-and-proof-audit.md) explains the positive-color domain, the valuation at zero and the index qualification; it also documents the infinite steps in the two proofs. [Priority audit](../audit/literature-and-priority.md) addresses a separate question. Kernel replay cannot check a statement’s historical priority or the prose-only extensions.

## Distribution and provenance

The source supplement preserves the verified proof inputs, pinned public dependencies, kernel logs and integer certificates. The manuscript, citation and front matter identify Sarvesh Kapre and his public researcher profiles. The dependency archive retains upstream notices. Its only two normalized machine-local build traces are documented in the dependency ledger. The SHA-256 manifest covers the files distributed with this edition.
