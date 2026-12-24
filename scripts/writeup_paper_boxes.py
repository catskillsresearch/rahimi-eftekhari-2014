#!/usr/bin/env python3
# Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
"""Green source boxes (AI paraphrases), module titles, section blurbs, and alignment
notes for the Preana (Eftekhari and Rahimi, 2014) Lean 4 formalization report.

Every green box (PAPER_BOXES entry) quotes the AI-written mathematical-English
paraphrase of the corresponding item in source_paraphrase.md, cited by its item ID
(D1, T5, E1, ...). No copy of Eftekhari and Rahimi (2014) and no verbatim quotation
or excerpt from it is included in this repository; the paper is cited only by
reference (references.bib).
"""

from __future__ import annotations

import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PARAPHRASE = ROOT / "source_paraphrase.md"

MODULE_TITLES: dict[str, str] = {
    "ROOT": "Library root",
    "Extensions": "Supporting robustness guards and boundary bounds",
    "Decisions": "Offer-scenario decisions, rule divergence, and reachable trajectories",
    "Basic": "Stakeholder profiles, pairwise votes, and the weighted median voter",
    "Probabilities": "Success, status-quo, and positive-change probabilities",
    "ExpectedUtility": "Component utilities, expected utility of a challenge, and offer scenarios",
    "RiskLearning": "Risk normalization and the reinforcement-learning risk update",
    "CaseStudies": "Exact rational checks of the three case-study inputs",
}

# Which paraphrase items (in source_paraphrase.md order) go into each module's green boxes.
MODULE_ITEMS: dict[str, list[str]] = {
    "Basic": ["D1", "D2", "D3", "T1", "T2", "T3", "T4"],
    "Probabilities": ["D4", "T5", "T6", "D5", "T7", "T8", "D6", "T9"],
    "ExpectedUtility": ["D7", "D8", "T10", "T11", "T12", "D9", "D10", "T13"],
    "RiskLearning": ["D11", "D12", "T14", "D13", "D14", "T15"],
    "CaseStudies": ["E1", "E2", "E3"],
    "Extensions": ["X1", "X2", "X3", "X4", "X5", "X6", "X7"],
    "Decisions": ["X8", "X9", "X10", "X11"],
}

SECTION_BLURBS: dict[str, str] = {
    "Section1": (
        "The model input consists of three arrays per stakeholder: ideal position, capability, "
        "and salience (D1). Pairwise votes weighted by capability and salience (D2, Eq. 1) define "
        "each player's total support, and the median voter (D3) is the position preferred by more "
        "votes. This chapter covers the profile structure, the vote definitions, and the results "
        "T1-T4, including Preana's weighted aggregate-distance analogue of Black's median voter theorem and the "
        "existence of a weighted median among the players' positions."
    ),
    "Section2": (
        "The probability of success $P$ (D4, Eq. 4), the probability of status quo $Q$ (D5), and "
        "the probability of positive change $T$ (D6). The printed formulas for $P$ and $Q$ "
        "can leave $[0, 1]$, as explicit counterexamples show (T5, T7), and refined formulas are "
        "proved to lie in $[0, 1]$ (T6, T8); $T$ is shown to take values in $\\{0, 1\\}$ and to "
        "characterize when a move of the challenged player toward the median brings it closer (T9)."
    ),
    "Section3": (
        "The component utilities of success, failure, status quo, improvement, and worsening "
        "(D7, D8), the game-tree expected utility of a challenge (D9, Eqs. 2-3), and the "
        "six-sector classification of offer outcomes (D10). The printed base of the improvement "
        "utility can be negative, as an explicit counterexample shows (T10), and the refined "
        "base (T11) keeps the bases in range; ordering, boundedness, monotonicity in the "
        "risk exponent, risk-neutral identities (T12), and properties of the expected utility and "
        "scenario classification (T13) are proved."
    ),
    "Section4": (
        "The normalized risk score $R$ (D11, Eq. 5), the security/risk exponent $r$ (D12, Eq. 6), "
        "the seven-outcome learning-matrix update (D13), and the reinforcement-learning risk "
        "update (D14, Eq. 7). The ranges, endpoint values, antitonicity, and reciprocity of the "
        "risk factor are proved (T14), as are the direction of the learning update and "
        "the single-update results showing that a suitable signed integer learning entry "
        "pushes one update outside $[1/2, 2]$ (T15)."
    ),
    "Section5": (
        "The three numeric case studies: the oil floor price (E1, Tables 1-2), the delay before "
        "EU emission standards for medium-sized automobiles (E2, Table 3), and Iran's 2013 "
        "presidential election (E3, Table 4). The input data are encoded exactly as rational "
        "numbers, and total weights, initial weighted medians, and the Table 1 versus Table 2 "
        "discrepancy on MILITARY's initial position are checked by exact rational arithmetic."
    ),
    "Section8": (
        "Decision-level consequences of the robustness extensions beyond the paper: when the "
        "refined Eq. (4) win probability changes Preana's selected offer scenario, illustrated on "
        "Case Studies 2 and 3 (X8); non-vacuous empty-profile coverage via a position-based win "
        "probability (X9); an exact decomposition characterizing when Preana's aggregate-distance "
        "rule diverges from weighted majority on the line, with a 3-player tightness example and "
        "a Case Study 1 scenario flip (X10); and endogenous multi-round bargaining trajectories "
        "showing risk inversion below zero, reachable escape, and a round-8 scenario flip between "
        "clamped and unclamped updates at Case Study 3 parameters (X11)."
    ),
    "Section7": (
        "Extensions beyond the paper, added after the Palomar review: robust guarded variants of "
        "the success probability, normalized votes, status-quo probability, risk score, risk factor, "
        "utilities and expected utility (X1, X4, X6); the finite-round escape of the repeated-outcome "
        "trajectory and a clamped update (X2); Black's median voter theorem for weighted majority "
        "(X3); and the perceived expected utility with exponent $r_{ji}$ (X5). These guards and "
        "stronger results go beyond the paper."
    ),
    "Section6": (
        "The root import barrel Bargaining.lean re-exports the seven modules of the library."
    ),
}

ALIGNMENT: dict[str, str] = {
    "Basic": (
        "A profile bundles positions, capabilities, and saliences as functions "
        "$\\operatorname{Fin} n \\to \\mathbb{R}$ together with the proofs $c_i \\ge 0$, "
        "$s_i \\ge 0$, and $s_i \\le 1$; weights $w_i = c_i s_i$ are therefore nonnegative. "
        "The issue span $\\Delta$ is an explicit parameter `span` of "
        "`pairwiseVote` and `totalSupport`, not computed from the profile. "
        "Division by the span uses Lean's totalized division: for an arbitrary span, including "
        "$\\operatorname{span} = 0$, the normalized antisymmetry, self-vote, and total-support "
        "identities (`pairwiseVote\\_antisymm`, `pairwiseVote\\_self`, `totalSupport\\_eq`) "
        "hold, and a zero span makes every normalized vote and every total support $0$, where "
        "the paper's quotient is undefined. The ordering and maximization results "
        "`totalSupport\\_le\\_iff\\_weightedL1\\_ge` and "
        "`weightedMedian\\_maximizes\\_totalSupport` assume $0 < \\operatorname{span}$. "
        "The Condorcet comparison is Preana's weighted aggregate-distance rule, which uses "
        "the sum of weighted distance differences rather than weighted majority counts. "
        "The weighted median is defined for an arbitrary real $\\mu$, not only at player positions, "
        "and `IsCondorcetWinner` quantifies over every real alternative $y$."
    ),
    "Probabilities": (
        "Both the printed and the refined formulas are formalized as separate definitions "
        "(`probSuccessPrinted` / `probSuccess`, `probStatusQuoPrinted` / "
        "`probStatusQuo`). The counterexamples are existential statements over explicit "
        "profiles or parameter functions. The status-quo probabilities take the salience and "
        "success-probability functions $S, P : \\operatorname{Fin} n \\to \\mathbb{R}$ as "
        "parameters and assume $S_k, P_k \\in [0, 1]$ only for third parties $k \\ne i$, $k \\ne j$. "
        "When the refined denominator $\\sum_k |a_k(i, j)|$ is zero, which happens for "
        "distinct players with the same position or when all weights are zero, the "
        "mathematical quotient is undefined and Lean's totalized division returns $0$ for "
        "both $P_{\\mathrm{ref}}(i, j)$ and $P_{\\mathrm{ref}}(j, i)$; the range bound of "
        "`probSuccess\\_mem\\_Icc` holds there, but the two values sum to $0$. "
        "Complementarity `probSuccess\\_add\\_symm` assumes "
        "$0 < \\sum_k |a_k(i, j)|$."
    ),
    "ExpectedUtility": (
        "Utilities use Mathlib's real power $b \\,\\hat{}$ $r$. The printed improvement base "
        "(`betterBasePrinted`) and the refined bases (`betterBase`, "
        "`worseBase`) are separate definitions; the bounds in T11 are stated for the "
        "refined bases with $\\operatorname{span} = x_{\\max} - x_{\\min}$ and all three positions "
        "in $[x_{\\min}, x_{\\max}]$. The expected utility takes its nine inputs as plain real "
        "arguments, so its properties do not depend on how $P$, $Q$, $T$, or the component "
        "utilities are computed. Substituting the perceived exponent $r_{ji}$ of Eq. 3 is a "
        "way of using this generic formula, left to the caller."
    ),
    "RiskLearning": (
        "The learning-matrix entry $L$ is an integer, and the update adds "
        "$\\beta \\cdot S_i \\cdot L$. The results "
        "`updateRisk\\_escapes\\_below\\_zero` and "
        "`updateRisk\\_escapes\\_above\\_two` exhibit a single signed integer $L$ (a single "
        "update step) for arbitrary $\\beta > 0$, $S_i > 0$, and initial $r$; the auxiliary "
        "`iterateRisk` records repeated rounds but is not used by any theorem."
    ),
    "CaseStudies": (
        "Case-study data are lists of rational records (`PlayerQ`) so that all checks "
        "are decided by exact rational arithmetic. `isWeightedMedianQ` is the rational "
        "analogue of `IsWeightedMedian`; the median theorems prove that the stated "
        "position is a weighted median, not that it is the only one. Player names appear only "
        "in comments; the theorems refer to list indices (index 5 is MILITARY, index 9 is "
        "BUSINESS in the oil data)."
    ),
    "Extensions": (
        "Extension beyond the paper. Every declaration in this file is new; no definition or "
        "theorem of the earlier modules is changed. Each robust variant has an explicit fallback "
        "and agrees with the original or refined definition whenever that definition is well-defined "
        "and its inputs are in range; its range properties hold with no hypotheses."
    ),
    "ROOT": "",
}


def _parse_items() -> dict[str, tuple[str, str]]:
    """Return {item_id: (title, paraphrase body)} parsed from source_paraphrase.md."""
    text = PARAPHRASE.read_text(encoding="utf-8")
    items: dict[str, tuple[str, str]] = {}
    parts = re.split(r"^### ", text, flags=re.M)
    for part in parts[1:]:
        head, _, body = part.partition("\n")
        m = re.match(r"^([DTEX]\d+)\.\s+(.*)$", head.strip())
        if not m:
            continue
        body = re.split(r"^---\s*$", body, flags=re.M)[0]
        body = re.split(r"^- \*\*Outcome:\*\*", body, flags=re.M)[0]
        items[m.group(1)] = (m.group(2).strip(), body.strip())
    return items


def _build_boxes() -> dict[str, list[dict]]:
    items = _parse_items()
    out: dict[str, list[dict]] = {}
    for mod, ids in MODULE_ITEMS.items():
        boxes = []
        for iid in ids:
            title, body = items[iid]
            boxes.append({"ref": f"item {iid}: {title}", "text": body})
        out[mod] = boxes
    return out


PAPER_BOXES: dict[str, list[dict]] = _build_boxes()
