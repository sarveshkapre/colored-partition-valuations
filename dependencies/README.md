# Source provenance and prerequisites

Lean 4.36.0 is pinned in `lean/lean-toolchain`. The release used Lean commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and Lake 5.0.0-src+611c117. The compiler, its bundled standard library and the operating-system tools are platform prerequisites. The source archive contains the libraries imported by the project, including the pinned Mathlib and its full Lake dependency set. With the specified Lean toolchain already installed, the clean proof build works with networking disabled. [Lean release](https://github.com/leanprover/lean4/releases/tag/v4.36.0)

| Package | Pinned Git commit |
|---|---|
| mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| plausible | `054b228ce0ac61d767c6e71ba73a24728f191b72` |
| LeanSearchClient | `4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9` |
| importGraph | `8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0` |
| proofwidgets | `2f0f3520daeac2d9310ff25b7a877a0e5cdaa203` |
| aesop | `66ff77cf0c4c898799e4b94d14db55f7a02d0c5a` |
| Qq | `ff055a2fcc835935e0ae607339b455a5f5896b4b` |
| batteries | `b4b25a3886a16daacaf6615c2eea7170a6e8f458` |
| Cli | `50810f72af7618bee62fe9800dc26e806c188703` |

The [upstream lock](upstream-lock.json) gives the repository URL and revision of every package. The project’s execution manifest resolves those packages to paths under `lean/vendor`. Do not run `lake update` when reproducing this snapshot. The source archive contains 9,325 regular entries covering the library trees, their Lake configurations, license files, checked-in widget build resources and the Mathlib data used at elaboration. Archives were taken from the indicated Git trees. Two upstream widget trace files contained machine-local paths. The distribution removes the trace log and normalizes those input paths while preserving build hashes. The [normalization ledger](trace-normalization.json) lists file, original SHA-256, and distribution SHA-256 in that order. The Lean source is unmodified by those changes.

The proof-source archive has SHA-256 `6698b3022bd061cb21a67ef06923900d068f847f56be5a4660a9f945086a4b05`. The official Lean replay utility is `leanchecker`. For the separately implemented Rust checker, the reference run used Nanoda 0.4.17 and the Lean 4.36.0 proof exporter with exchange format 3.1.0. Set the pinned toolchain’s bin directory on PATH if your installation exposes only Elan shims. In installations with a separately supplied checker, put the matching Nanoda executable on PATH. The bundled proof-term certificate can be verified with Nanoda and Python alone. [Nanoda](https://github.com/ammkrn/nanoda_lib) · [Lean proof interchange](https://github.com/leanprover/lean4export)

All Python computations use the standard library. Use Python 3.10 or newer, in normal execution mode so the computational assertions are active. Typesetting uses pdfLaTeX with the standard article, Latin Modern fonts, AMS packages, booktabs, geometry and hyperref. The reference build used pdfTeX 1.40.29 in TeX Live 2026. Different compatible TeX installations can produce a different byte hash.
