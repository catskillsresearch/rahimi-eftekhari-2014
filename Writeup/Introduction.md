# Introduction

## Overview of the paper and formalization

Zahra Eftekhari and Shahram Rahimi's *"Preana: Game Theory Based Prediction with Reinforcement Learning"* (*Natural Science* 6(13) (2014), 1108–1121) [@EftekhariRahimi2014] presents Preana, a computational reconstruction of Bruce Bueno de Mesquita's expected-utility model for predicting negotiated outcomes [@BdM1985; @BdM1997; @BdMStokman1994], extended by a reinforcement-learning rule that adjusts each stakeholder's risk attitude toward each other stakeholder from the outcomes of earlier offers. The input is a finite set of stakeholders, each with a capability, an ideal position on a one-dimensional issue scale, and a salience. Votes weighted by capability and salience determine a median voter position, following Black's median voter theorem [@Black1948]; stakeholders then exchange offers based on expected utilities computed from a game tree, and the median voter position at the end of the process is the predicted outcome.

This report documents a mechanically checked Lean 4 / Mathlib formalization [@Lean4; @Mathlib] of the mathematical content of Eftekhari and Rahimi (2014), organized by the item identifiers of the AI-written paraphrase in `source_paraphrase.md` (D1–D14 for definitions, T1–T15 for claims and properties, E1–E3 for case studies). The library builds cleanly under `leanprover/lean4:v4.36.0-rc2` and Mathlib `v4.36.0-rc2` with zero errors, zero warnings, no `sorry`, `admit`, `axiom`, or `native_decide`, and depends only on Lean's three standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Library structure and module dependencies

The library is organized into five mathematical modules, together with a root import barrel `Preana.lean`:

| Module | Paraphrase items | Main contents |
|---|---|---|
| `Preana/Basic.lean` | D1–D3, T1–T4 | Stakeholder profiles, weights, pairwise votes and total support, weighted median and Condorcet winner, Black's weighted median voter theorem |
| `Preana/Probabilities.lean` | D4–D6, T5–T9 | Printed and repaired success probability $P$, printed and repaired status-quo probability $Q$, positive-change probability $T$ |
| `Preana/ExpectedUtility.lean` | D7–D10, T10–T13 | Component utilities, printed and repaired improvement/worsening bases, expected utility of a challenge, six-sector scenario classification |
| `Preana/RiskLearning.lean` | D11–D14, T14–T15 | Normalized risk score $R$, risk factor $r$, learning-matrix update, reinforcement-learning risk update |
| `Preana/CaseStudies.lean` | E1–E3 | Exact rational encodings of the three case-study inputs and checks of their initial statistics |
| `Preana.lean` | Root | Imports all five modules |

@import "Preana.svg" {code_block=false, caption="Module import graph of the Preana library (an arrow from A to B means that A imports B)"}

Each chapter below covers one Lean file. It opens with a short orientation and a Graphviz dependency blueprint of the declarations inside that file, followed by one subsection per Lean file. Each module subsection has three parts in order: (1) green boxes quoting the **AI paraphrase** of the corresponding items of Eftekhari and Rahimi (2014) from `source_paraphrase.md`, cited by item ID (omitted only for the root import barrel), (2) an AI-generated mathematical-English translation of every declaration in the module with alignment notes, and (3) a clickable link to the source file on GitHub followed by its pretty-printed Lean 4 listing. The green boxes contain the AI paraphrase, not the paper's words.

## Dependencies

- **Black's median voter theorem.** The paraphrase (D3, T3) invokes the one-dimensional median voter theorem [@Black1948]. It is proved here from first principles in weighted form (`weightedMedian_isCondorcetWinner`, `weightedMedian_minimizes_L1`), without importing any external formalization.
- **Bueno de Mesquita's expected-utility model.** The formulas for pairwise votes, expected utilities, success and status-quo probabilities, and risk are presented in the paper as reconstructions of Bueno de Mesquita's model [@BdM1985; @BdM1997; @BdMStokman1994]. The Lean definitions follow the formulas as formalized from the paraphrase; the underlying works are not formalized separately.
- **Reinforcement learning.** The learning-matrix update is inspired by Q-learning, but the formalized statements concern only the integer increments and the additive update of Eq. 7.
- **Lean and Mathlib.** The library depends only on Lean 4 (`leanprover/lean4:v4.36.0-rc2`) [@Lean4] and Mathlib (`v4.36.0-rc2`) [@Mathlib], with no external vendored Lean packages. It uses Mathlib's finite sums and products, real powers (`Real.rpow`), and rational arithmetic.

## Judgment calls, repairs, and divergences

1. **Probability of success (Eq. 4), T5/T6.** The printed formula divides the positive net support by the signed sum $\sum_k a_k$. `probSuccessPrinted` formalizes the printed formula and is refuted by three explicit two-player counterexamples (value $> 1$, value $< 0$, and zero denominator with nonzero absolute support). The repaired `probSuccess` puts $\sum_k |a_k|$ in the denominator; it is proved to lie in $[0, 1]$ for every profile, and to satisfy $P(i,j) + P(j,i) = 1$ when $\sum_k |a_k(i,j)| > 0$.
2. **Status-quo probability $Q$, T7/T8.** The printed product uses factors $P_k + (1 - S_k)$, which can exceed $1$. `probStatusQuoPrinted` is refuted by an explicit instance with value $13/10$. The repaired `probStatusQuo` uses $S_k P_k + (1 - S_k)$ and is proved to lie in $[0, 1]$ when $S_k, P_k \in [0, 1]$ for all third parties $k \ne i$, $k \ne j$.
3. **Improvement and worsening utility bases, T10/T11.** The printed base of $U_{bi}$ multiplies $|x_i - \mu|$ by $|x_i - x_j|$ and divides once by the span, so it is not dimensionless and can be negative; `betterBasePrinted_neg_counterexample` gives the value $-1/2$. The repaired bases `betterBase` and `worseBase` use the sum of the two distances. Only the repaired improvement base is paired with a printed counterpart in Lean; the printed worsening base is not separately defined. The bounds of T11 are proved for the repaired bases and utilities.
4. **Reinforcement-learning risk update (Eq. 7), T15.** The update is formalized exactly as an additive step $r + \beta S_i L$ with integer $L$. It is proved that the update moves $r$ in the direction of the sign of $L$ when $\beta, S_i > 0$, and that it is unbounded: for any $\beta > 0$, $S_i > 0$ and any initial $r$, some single update leaves $[1/2, 2]$. No clamping repair is introduced; the result is recorded as a property of the stated update.
5. **Span parameter.** The issue span $\Delta$ is an explicit parameter of `pairwiseVote` and `totalSupport` rather than a value computed from the profile; the results that divide by it assume $0 < \operatorname{span}$.
6. **Total support includes the self-vote.** `totalSupport` sums $v^{jm}$ over all players $m$, including $m = j$; since $v^{jj} = 0$ (`pairwiseVote_self`), this does not change the value.
7. **Case-study encoding.** The case-study inputs are transcribed as exact rationals from the paper's input tables. `cs1_median_is_business` and `cs1_table2_median_is_business` prove that $55/4$ is a weighted median; they do not assert uniqueness. Table 1 and Table 2 disagree on MILITARY's initial position ($14.10$ versus $14.00$); both lists are encoded, and the discrepancy and the equality of the initial medians are proved.
8. **Multi-round simulation not formalized.** The round-by-round position trajectories and final predictions reported in the paper's tables and figures are not formalized. The paper does not specify the thresholds that separate the offer sectors, the rule by which players move after offers (beyond a weighted average of expectations), tie-breaking in offer selection, or how capabilities are updated between rounds. Only the initial-round quantities computable from the input tables are checked.
9. **Editorial observations.** The paraphrase records that the printed Eq. 3 repeats a superscript and that the printed Eq. 5 sums over an index named $i$; these do not affect the Lean definitions, which use one expected-utility formula and plain real arguments for the risk score.

## What is novel

- Explicit, machine-checked counterexamples to the printed formulas for $P$ (Eq. 4), $Q$, and the base of $U_{bi}$, with repaired formulas and proofs of their bounds.
- A machine-checked proof that the reinforcement-learning risk update of Eq. 7 can leave the interval $[1/2, 2]$.
- A machine-checked weighted form of Black's one-dimensional median voter theorem, tied to the paper's total-support score.
- Exact rational verification of the initial weighted medians of the three case studies, including the Table 1 versus Table 2 discrepancy on MILITARY's initial position.

## Provenance, AI tooling, and paraphrase notice

**Provenance.** None of the paper's authors was contacted. Lars Warren Ericson (Catskills Research Company) directed the formalization, verification, and writeup, and takes responsibility for this report.

**AI tools used.** Grok Bot [@ai-grok-bot] wrote the AI paraphrase `source_paraphrase.md`, the Lean 4 library, the counterexamples and repairs, the exact rational case-study checks, and this report, including the green AI-paraphrase boxes and the mathematical-English translations of every Lean declaration.

**Copyright, license, and paraphrase notice.** No copy of Eftekhari and Rahimi (2014) and no verbatim quotation or excerpt from it or from any other third-party publication is included in this repository. The paper is cited only by bibliographic reference, as *Natural Science* 6(13) (2014), 1108–1121, DOI [10.4236/ns.2014.613099](https://doi.org/10.4236/ns.2014.613099) [@EftekhariRahimi2014]. The green boxes throughout this report quote the AI-written mathematical-English paraphrase in `source_paraphrase.md`, cited by item ID. All Lean 4 code, scripts, writeup sources, and `Preana.pdf` in this repository are original work licensed under the Apache License, Version 2.0, copyright 2026 Lars Warren Ericson (Catskills Research Company).
