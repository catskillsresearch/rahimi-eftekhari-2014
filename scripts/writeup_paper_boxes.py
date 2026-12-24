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
}

SECTION_BLURBS: dict[str, str] = {
    "Section1": (
        "The model input consists of three arrays per stakeholder: ideal position, capability, "
        "and salience (D1). Pairwise votes weighted by capability and salience (D2, Eq. 1) define "
        "each player's total support, and the median voter (D3) is the position preferred by more "
        "votes. This chapter covers the profile structure, the vote definitions, and the results "
        "T1-T4, including Black's one-dimensional median voter theorem for weighted votes and the "
        "existence of a weighted median among the players' positions."
    ),
    "Section2": (
        "The probability of success $P$ (D4, Eq. 4), the probability of status quo $Q$ (D5), and "
        "the probability of positive change $T$ (D6). The printed formulas for $P$ and $Q$ are "
        "refuted by explicit counterexamples (T5, T7) and replaced by repaired formulas that are "
        "proved to lie in $[0, 1]$ (T6, T8); $T$ is shown to take values in $\\{0, 1\\}$ and to "
        "characterize when a move of the challenged player toward the median brings it closer (T9)."
    ),
    "Section3": (
        "The component utilities of success, failure, status quo, improvement, and worsening "
        "(D7, D8), the game-tree expected utility of a challenge (D9, Eqs. 2-3), and the "
        "six-sector classification of offer outcomes (D10). The printed base of the improvement "
        "utility is refuted (T10) and repaired (T11); ordering, boundedness, monotonicity in the "
        "risk exponent, risk-neutral identities (T12), and properties of the expected utility and "
        "scenario classification (T13) are proved."
    ),
    "Section4": (
        "The normalized risk score $R$ (D11, Eq. 5), the security/risk exponent $r$ (D12, Eq. 6), "
        "the seven-outcome learning-matrix update (D13), and the reinforcement-learning risk "
        "update (D14, Eq. 7). The ranges, endpoint values, antitonicity, and reciprocity of the "
        "risk factor are proved (T14), as are the direction of the learning update and its "
        "unbounded drift outside $[1/2, 2]$ (T15)."
    ),
    "Section5": (
        "The three numeric case studies: the oil floor price (E1, Tables 1-2), the delay before "
        "EU emission standards for medium-sized automobiles (E2, Table 3), and Iran's 2013 "
        "presidential election (E3, Table 4). The input data are encoded exactly as rational "
        "numbers, and total weights, initial weighted medians, and the Table 1 versus Table 2 "
        "discrepancy on MILITARY's initial position are checked by exact rational arithmetic."
    ),
    "Section6": (
        "The root import barrel Preana.lean re-exports the five modules of the library."
    ),
}

ALIGNMENT: dict[str, str] = {
    "Basic": (
        "A profile bundles positions, capabilities, and saliences as functions "
        "$\\operatorname{Fin} n \\to \\mathbb{R}$ together with the proofs $c_i \\ge 0$, "
        "$s_i \\ge 0$, and $s_i \\le 1$; weights $w_i = c_i s_i$ are therefore nonnegative. "
        "The issue span $\\Delta$ is an explicit parameter `span` of "
        "`pairwiseVote` and `totalSupport`, not computed from the profile. "
        "The weighted median is defined for an arbitrary real $\\mu$, not only at player positions, "
        "and `IsCondorcetWinner` quantifies over every real alternative $y$."
    ),
    "Probabilities": (
        "Both the printed and the repaired formulas are formalized as separate definitions "
        "(`probSuccessPrinted` / `probSuccess`, `probStatusQuoPrinted` / "
        "`probStatusQuo`). The counterexamples are existential statements over explicit "
        "profiles or parameter functions. The status-quo probabilities take the salience and "
        "success-probability functions $S, P : \\operatorname{Fin} n \\to \\mathbb{R}$ as "
        "parameters and assume $S_k, P_k \\in [0, 1]$ only for third parties $k \\ne i$, $k \\ne j$."
    ),
    "ExpectedUtility": (
        "Utilities use Mathlib's real power $b \\,\\hat{}$ $r$. The printed improvement base "
        "(`betterBasePrinted`) and the repaired bases (`betterBase`, "
        "`worseBase`) are separate definitions; the bounds in T11 are stated for the "
        "repaired bases with $\\operatorname{span} = x_{\\max} - x_{\\min}$ and all three positions "
        "in $[x_{\\min}, x_{\\max}]$. The expected utility takes its nine inputs as plain real "
        "arguments, so its properties do not depend on how $P$, $Q$, $T$, or the component "
        "utilities are computed."
    ),
    "RiskLearning": (
        "The learning-matrix entry $L$ is an integer, and the update adds "
        "$\\beta \\cdot S_i \\cdot L$. The drift results "
        "`updateRisk\\_escapes\\_below\\_zero} and "
        "`updateRisk\\_escapes\\_above\\_two} exhibit a single integer $L$ (a single "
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
    "ROOT": "",
}


def _parse_items() -> dict[str, tuple[str, str]]:
    """Return {item_id: (title, paraphrase body)} parsed from source_paraphrase.md."""
    text = PARAPHRASE.read_text(encoding="utf-8")
    items: dict[str, tuple[str, str]] = {}
    parts = re.split(r"^### ", text, flags=re.M)
    for part in parts[1:]:
        head, _, body = part.partition("\n")
        m = re.match(r"^([DTE]\d+)\.\s+(.*)$", head.strip())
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
