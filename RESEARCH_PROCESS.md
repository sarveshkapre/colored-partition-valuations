# How the two proofs were found and checked

Sarvesh Kapre · Independent Researcher · November 2026

The aim was to take a published open question from its original statement to a proof or counterexample that a reader could reproduce. Kapre chose the research direction, asked for tests that could distinguish competing claims, and required a formal proof of each infinite assertion. OpenAI ChatGPT and OpenAI Codex generated mathematical arguments, counterexamples and Lean developments, wrote verification programs, compared sources and drafted the exposition. Lean and Nanoda checked supplied terms. Neither a checker nor a numerical experiment makes an attribution decision. [Ulas and Żmija, pp. 658–659](https://doi.org/10.1007/s11139-020-00256-z) · [Statement audit](audit/statement-and-proof-audit.md)

## Why these questions

On 26 November the broader project screened 417 problem records and shortlisted 30 statements. Some records overlapped. The screening favored a precisely stated problem, an exact calculation cheap enough to falsify a conjecture, and a route from examples to a general argument. Those 417 records were a selection pool. There is no complete count of comparable problems actually attempted and left unsolved, so a success rate cannot be inferred.

The two partition questions arose later, while the project was studying coefficient extraction for colored binary partitions. A digit of the index selects the even or the odd coefficients of a series. That operation can be represented algebraically, computed exactly, and iterated. It gave the binary question a plausible route beyond a search for counterexamples. The same article posed a base-four question where finite-state behavior and unboundedness could be distinguished in the same language. The starting series was taken from the published paper, including its extra colors for parts of size one. [Definition and crosswalk](audit/statement-and-proof-audit.md)

## Prompts that changed the work

These are selected excerpts from the human author's research requests. The first two are quoted verbatim. The remaining instructions are summarized for publication. They describe decisions about this investigation rather than the full conversations.

> can we get the whole 6.6 proof into Lean now, including the infinite induction? i want Lean to check the full theorem.

> can we do the same for 6.5 now? i want Lean to check the full disproof, including why the valuations are unbounded at m=1023.

Kapre had also asked to check the original problem statement, choose a target suited to the available methods and investigate locally. During preparation he requested an audit for mismatches between the formal and published statements, an independent kernel replay, exact computational certificates, and a distinction between written and formal results on Problem 6.7. His release instruction was to state the mathematics while leaving historical priority open.

## The mathematical turning points

| Stage | Binary odd parts, Conjecture 6.5 | Four-ary valuations, Conjecture 6.6 |
|---|---|---|
| What the finite checks showed | At 1,023 colors and index 34 the odd-part valuation is 13. This refutes the proposed numerical bound 10. Direct multiplication gives 12 at index 418. | Finite sections located starting states for the exceptional color class. A preliminary Lean file checked 32 seed residues and a relation between the first two coefficients. |
| Where an approach stopped | Arbitrarily many counterexamples with different color counts would still allow a separate bound at every fixed color count. Even a very large value at one index leaves that possibility open. | The leading logarithm term determines valuations for sufficiently divisible colors. It leaves other positive colors untreated. An exceptional starting state observed at one precision does not guarantee a lift at all precisions. |
| What changed the proof | An earlier written approach analyzed an eigenvalue of a two-adic digit operator. The formal proof uses integer polynomials instead. After the digits of 34, repeating the block 0,1,1 (low digit first) gives a difference that can be doubled in precision one bit at a time. At each step one of two indices gives the next exact level and the other can be lifted again. | The proof splits by the color count modulo eight. Congruences for the inverse series and finite section identities supply the bounded cases. For every exceptional color count the initial state enters an invariant. At each stage the next digit can be chosen to gain divisibility and preserve the invariant. |
| What finally followed | At this single color count, every finite level at least 12 occurs infinitely often, at positive indices. | Exactly the positive colors congruent to 6 modulo 8 give an unbounded base-four valuation. A six-state automaton suffices in each other class. All six original assertions follow, with positive index in part (5). |

The binary variation over infinitely many color counts is a separate written theorem. The signed extension, the binary-automaton corollary for Problem 6.7, and the broader prime-power result also have written proofs. The full classification asked for in Problem 6.7 remains open. [Mathematical proofs](manuscript/main.pdf) · [Lean declaration index](lean/AuditAxioms.lean)

## Timeline and execution record

Dates use Pacific local time. The times below identify saved mathematical artifacts. They do not measure uninterrupted discovery or billed inference.

| Date | Recorded milestone |
|---|---|
| 26 November 2026 | Problem selection and exact-computation strategy recorded for the broader project. |
| 27 November, 21:36 and 21:43 | The binary finite-certificate module and the base-four seed module, respectively, were created. Neither previous certificate covered its full conjecture. |
| 27 November, 22:08 and 22:29 | The base-four six-part theorem module and then the binary fixed-parameter disproof module were created. Both have recorded Lean replays on that date. |
| 27 November | The combined clean build, independent kernel check, source-statement audit and certificate regeneration were recorded in the review package. |
| 27–28 November | The author edition, provenance record and additional verification measurements were prepared. |

| Measurement | What is known |
|---|---|
| AI system and configuration | OpenAI ChatGPT and OpenAI Codex were used in an iterative, human-directed workflow. Product-level attribution is available for release. The record does not identify a model for every individual prompt. Per-call sampling settings, reasoning settings, hardware allocation and seeds for the discovery runs are unavailable. |
| Discovery duration and compute | The dates and artifact sequence above are recoverable. Total active model time, GPU-hours, tokens attributable to these two proofs and the number of calls across the full investigation were not recorded at this scope. |
| Estimated discovery cost | Unavailable. The available usage records do not distinguish payment sources or assign a monetary value to these two theorems. Dates and verification timings do not support a dollar estimate. |
| Formal build | Lean 4.36.0; the recorded reference build used eight Lean threads and completed 6,496 Lake jobs. The log reports individual jobs of 3.0 s for BaseFourUnbounded, 2.0 s for OddPartLifting and 1.6 s and 1.7 s for the main 6.5 and 6.6 modules. Jobs can overlap. These are job durations. |
| Independent replay | Nanoda 0.4.17 accepted 20,141 declarations in the proof closure of 24 named results. A timed rerun of the exported certificate took 17.55 s elapsed and 17.59 s of child-process CPU time. Its scope includes decompression and checking the stored terms. |
| Exact arithmetic | The four reference scripts took 0.03, 0.30, 0.11 and 0.07 s elapsed in one sequential rerun. The direct product and the independent logarithmic derivative reproduce the binary witnesses. The base-four script compares 8,192 coefficients with direct counts. |

[Cold build log](evidence/clean-build.log) · [Timed commands and outputs](evidence/verification-timings.txt) · [Toolchain and Mathlib pins](dependencies/README.md) · [Axiom reports](evidence/axioms.log)

## What a reader can check

The paper provides ordinary mathematical proofs. The formal development starts from the coefficients of the colored Euler products. In particular, the zero convention in the published valuation is handled explicitly, and the shifted indices in the two base-four recurrences are part of the checked theorems. The standalone terms can be replayed independently of the discovery systems. The literature comparison credits the original conjectures and the earlier prime-base results, and documents possible overlap with earlier work. [Proof replay instructions](README.md) · [Source comparison and priority](audit/literature-and-priority.md)

As a separate check on the formal statements, a Lean challenge file spells out six targets, including both Euler-product interpretations and all six parts of the base-four conjecture. Lake Comparator accepted the proved declarations against these targets. The challenge imports shared definitions for the underlying counting series. Readers can compare those definitions and the challenge with the original paper. [Challenge and scope](comparator/README.md) · [Comparison output](evidence/statement-comparison.log)

The reporting choices draw on the Advisory Group on Mathematics and Artificial Intelligence's 29 September recommendations, especially its discussion of problem selection, research prompts, compute reporting and formal artifacts. Kapre is employed by OpenAI and conducted this research in a personal capacity. Independent human peer review has not been obtained. [AGMAI recommendations](https://agmai.org/general-sep29/)
