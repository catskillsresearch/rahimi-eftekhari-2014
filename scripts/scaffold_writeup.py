#!/usr/bin/env python3
# Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
"""Scaffold the Preana writeup tree: one Markdown leaf per Lean module,
plus Graphviz blueprints for the overall module import graph and each section's
declaration dependency graph.
"""

from __future__ import annotations

import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN_DIR = ROOT / "Bargaining"
WRITEUP = ROOT / "Writeup"
GITHUB = "https://github.com/catskillsresearch/rahimi-eftekhari-2014/blob/main/"
SOURCE_LABEL = "AI paraphrase of Eftekhari and Rahimi (2014)"
BT = chr(96)

sys.path.insert(0, str(Path(__file__).resolve().parent))
from lean_decls import decls_of as lean_decls_of  # noqa: E402
from writeup_paper_boxes import PAPER_BOXES, MODULE_TITLES, SECTION_BLURBS, ALIGNMENT  # noqa: E402

SECTION_IDS = [
    "Section1",
    "Section2",
    "Section3",
    "Section4",
    "Section5",
    "Section8",
    "Section7",
    "Section6",
]

SECTION_TITLES = {
    "Section1": "Model Input and the Weighted Median Voter",
    "Section2": "Success, Status-Quo, and Positive-Change Probabilities",
    "Section3": "Expected Utilities and Offer Scenarios",
    "Section4": "Risk Normalization and Reinforcement Learning",
    "Section5": "Numeric Case Studies",
    "Section8": "Offer-Scenario Decisions, Rule Divergence, and Reachable Trajectories",
    "Section7": "Supporting Robustness Guards and Boundary Bounds",
    "Section6": "Library Root",
}

SECTION_MODULES = {
    "Section1": ["Basic"],
    "Section2": ["Probabilities"],
    "Section3": ["ExpectedUtility"],
    "Section4": ["RiskLearning"],
    "Section5": ["CaseStudies"],
    "Section8": ["Decisions"],
    "Section7": ["Extensions"],
    "Section6": ["ROOT"],
}

ALL_MODULES = ["Basic", "Probabilities", "ExpectedUtility", "RiskLearning", "CaseStudies", "Extensions", "Decisions", "ROOT"]

MODULE_GRAPH_LABELS = {
    "Basic": "Basic: profiles, votes, weighted median voter (D1-D3, T1-T4)",
    "Probabilities": "Probabilities: P, Q, T (D4-D6, T5-T9)",
    "ExpectedUtility": "ExpectedUtility: utilities, E(U), scenarios (D7-D10, T10-T13)",
    "RiskLearning": "RiskLearning: R, r, learning update (D11-D14, T14-T15)",
    "CaseStudies": "CaseStudies: oil, EU emissions, Iran 2013 (E1-E3)",
    "Extensions": "Extensions: supporting robustness guards and bounds (X1-X7)",
    "Decisions": "Decisions: scenario flips, rule divergence, trajectories (X8-X11)",
    "ROOT": "Library Root (Bargaining.lean)",
}

# Declarations shown in each section's blueprint, with short mathematical labels.
# Edges follow the declaration bodies: u -> v if v's body mentions u.
DECL_GRAPH_LABELS: dict[str, dict[str, str]] = {
    "Basic": {
        "Profile": "D1: Stakeholder profile",
        "Profile.weight": "Weight c_k s_k",
        "Profile.totalWeight": "Total weight W",
        "weightedL1": "Weighted L1 distance",
        "unnormPairwiseVote": "Unnormalized vote",
        "pairwiseVote": "D2: Pairwise vote (Eq. 1)",
        "totalSupport": "D2: Total support",
        "IsWeightedMedian": "D3: Weighted median",
        "IsCondorcetWinner": "D3: Condorcet winner",
        "pairwiseVote_antisymm": "T1: Vote antisymmetry",
        "totalSupport_le_iff_weightedL1_ge": "T2: Support vs L1",
        "weightedMedian_isCondorcetWinner": "T3: Median is Condorcet",
        "weightedMedian_minimizes_L1": "T3: Median minimizes L1",
        "weightedMedian_maximizes_totalSupport": "T3: Median max support",
        "exists_weightedMedian_player": "T4: Median exists",
    },
    "Probabilities": {
        "netSupport": "Net support a_k(i, j)",
        "probSuccessPrinted": "D4: Printed P (Eq. 4)",
        "probSuccess": "D4: Refined P",
        "probSuccessPrinted_gt_one_counterexample": "T5: Printed P > 1",
        "probSuccessPrinted_neg_counterexample": "T5: Printed P < 0",
        "probSuccessPrinted_zero_denom_counterexample": "T5: Printed denom. 0",
        "probSuccess_mem_Icc": "T6: Refined P in [0,1]",
        "probSuccess_add_symm": "T6: P(i,j)+P(j,i) = 1",
        "probStatusQuoPrinted": "D5: Printed Q",
        "probStatusQuo": "D5: Refined Q",
        "probStatusQuoPrinted_gt_one_counterexample": "T7: Printed Q > 1",
        "probStatusQuo_mem_Icc": "T8: Refined Q in [0,1]",
        "probPositiveChange": "D6: Positive change T",
        "probPositiveChange_iff_closer": "T9: T iff closer",
    },
    "ExpectedUtility": {
        "utilBase": "D7: u(b, r) = 2 - 4 b^r",
        "utilSuccess": "D7: Success utility",
        "utilFail": "D7: Failure utility",
        "utilStatusQuo": "D7: Status-quo utility",
        "betterBasePrinted": "D8: Printed U_bi base",
        "betterBase": "D8: Refined U_bi base",
        "worseBase": "D8: Refined U_wi base",
        "utilBetter": "D8: Improvement U_bi",
        "utilWorse": "D8: Worsening U_wi",
        "betterBasePrinted_neg_counterexample": "T10: Printed base < 0",
        "betterBase_mem_Icc": "T11: U_bi base in [0,1/2]",
        "worseBase_mem_Icc": "T11: U_wi base in [1/2,1]",
        "util_ordering": "T11: U_fi <= U_sq <= U_si",
        "util_better_worse_ordering": "T11: U_wi <= U_sq <= U_bi",
        "utilBase_mono_r": "T12: Monotone in r",
        "utilSuccess_add_utilFail_one": "T12: Risk-neutral zero sum",
        "expectedUtility": "D9: Expected utility E(U)",
        "expectedUtility_self_statusQuo": "T13: Self-challenge = 0",
        "expectedUtility_mono_P": "T13: Monotone in P",
        "classifyScenario": "D10: Scenario classifier",
        "classifyScenario_swap": "T13: Swap symmetry",
    },
    "RiskLearning": {
        "riskScore": "D11: Risk score R (Eq. 5)",
        "riskFactor": "D12: Risk factor r (Eq. 6)",
        "riskScore_mem_Icc": "T14: R in [-1,1]",
        "riskFactor_mem_Icc": "T14: r in [1/2,2]",
        "riskFactor_strictAntiOn": "T14: r decreasing",
        "riskFactor_neg": "T14: r(-R) = 1/r(R)",
        "learnDelta": "D13: Learning increments",
        "updateLearn": "D13: Learning update",
        "updateRisk": "D14: RL risk update (Eq. 7)",
        "updateRisk_gt_of_pos": "T15: Positive L raises r",
        "updateRisk_lt_of_neg": "T15: Negative L lowers r",
        "updateRisk_default_escapes_below_half": "T15: 0.49 < 1/2",
        "updateRisk_escapes_below_zero": "T15: Escapes below 0",
        "updateRisk_escapes_above_two": "T15: Escapes above 2",
    },
    "CaseStudies": {
        "PlayerQ": "Rational player record",
        "PlayerQ.weight": "Rational weight",
        "totalWeightQ": "Total weight",
        "leftWeightQ": "Left cumulative weight",
        "rightWeightQ": "Right cumulative weight",
        "isWeightedMedianQ": "Rational weighted median",
        "probSuccessQ": "Rational refined P",
        "cs1Table1": "E1: Oil data (Table 1)",
        "cs1Table2": "E1: Oil data (Table 2)",
        "cs1_totalWeight": "E1: W = 4181/400",
        "cs1_median_is_business": "E1: Median 13.75",
        "cs1_table2_median_is_business": "E1: Table 2 median 13.75",
        "cs1_military_discrepancy": "E1: MILITARY 14.10 vs 14.00",
        "cs2Table3": "E2: EU emissions data",
        "cs2_median_is_seven": "E2: Median 7",
        "cs2_probSuccess_UK_vs_Germany": "E2: P = 42/73",
        "cs3Table4": "E3: Iran 2013 data",
        "cs3_median_is_five": "E3: Median 5",
    },
}

LEAN_IMPORT_RE = re.compile(
    r"^\s*(?:public\s+)?import\s+Bargaining(?:\.(\S+))?",
    re.M,
)

TRANSLATIONS_PATH = WRITEUP / "english_translations.json"
MODULE_SUMMARY_KEY = "__module_summary__"
MISSING_TRANSLATIONS: list[str] = []
STALE_TRANSLATIONS: list[str] = []


def load_translations() -> dict[str, dict[str, str]]:
    if not TRANSLATIONS_PATH.is_file():
        raise SystemExit(f"missing {TRANSLATIONS_PATH.relative_to(ROOT)}")
    return json.loads(TRANSLATIONS_PATH.read_text(encoding="utf-8"))


TRANSLATIONS = load_translations()

GREEN_DIV = (
    '<div class="sourcequote" style="border:1px solid #2f7d57; background:#eef7f1; '
    'border-radius:4px; padding:0.1em 0.9em; margin:0.7em 0;">'
)


def leaf_name(mod: str) -> str:
    return "LibraryRoot" if mod == "ROOT" else mod


def lean_path(mod: str) -> Path:
    return (ROOT / "Bargaining.lean") if mod == "ROOT" else (LEAN_DIR / f"{mod}.lean")


def lean_rel(mod: str) -> str:
    return "Bargaining.lean" if mod == "ROOT" else f"Bargaining/{mod}.lean"


def lean_text(mod: str) -> str:
    return lean_path(mod).read_text(encoding="utf-8")


def imports_of(mod: str) -> list[str]:
    out: list[str] = []
    for m in LEAN_IMPORT_RE.findall(lean_text(mod)):
        out.append("ROOT" if not m else m.replace(".", "/"))
    return out


def pretty_title(mod: str) -> str:
    return MODULE_TITLES.get(mod, mod)


def undouble_tex(s: str) -> str:
    return s.replace("\\\\", "\\")


def format_math(boxes: list[dict]) -> str:
    parts = []
    for b in boxes:
        ref = b.get("ref", "").strip()
        page = b.get("page")
        if page and ref:
            loc = f"pp. {page}, {ref}" if ("–" in str(page) or "-" in str(page)) else f"p. {page}, {ref}"
        elif page:
            loc = f"p. {page}"
        else:
            loc = ref or "paper"
        parts.append(
            f"{GREEN_DIV}\n\n**{SOURCE_LABEL}, {loc}**\n\n"
            f"{b['text'].strip()}\n\n</div>\n"
        )
    return "\n".join(parts)


def summary_of(mod: str) -> str:
    if mod == "ROOT":
        return TRANSLATIONS["ROOT"][MODULE_SUMMARY_KEY].strip() + "\n"
    return (
        f"*AI-generated mathematical-English summary of {BT}{lean_rel(mod)}{BT} "
        f"(generated by Grok Bot (grok-bot); every declaration below is backed by machine-checked Lean 4 code).*\n"
    )


def english_of(mod: str, text: str) -> str:
    parts: list[str] = []
    note = ALIGNMENT.get(mod)
    if note:
        parts.append("**Alignment notes.** " + note.strip() + "\n")
    decls = lean_decls_of(text)
    if not decls:
        parts.append(
            "This file introduces no additional mathematical declarations "
            "(it is the root import barrel re-exporting all seven library modules).\n"
        )
    kind_map = {
        "def": "Definition",
        "abbrev": "Abbreviation",
        "structure": "Structure",
        "class": "Class",
        "inductive": "Inductive type",
        "theorem": "Theorem",
        "lemma": "Lemma",
        "instance": "Instance",
        "opaque": "Opaque definition",
    }
    table = TRANSLATIONS.get(mod, {})
    keys = set()
    for d in decls:
        kind = kind_map.get(d["kind"], d["kind"].capitalize())
        keys.add(d["key"])
        english = (table.get(d["key"]) or "").strip()
        if not english:
            MISSING_TRANSLATIONS.append(f"{mod}: {d['key']}")
            continue
        label = d["display"] or "anonymous instance"
        parts.append(f"**{kind}** ({BT}{label}{BT}). {english}\n")
    STALE_TRANSLATIONS.extend(
        f"{mod}: {k}" for k in table if k not in keys and k != MODULE_SUMMARY_KEY
    )
    return "\n".join(parts)


def write_leaf(sec: str, mod: str) -> str:
    leaf = leaf_name(mod)
    out = WRITEUP / sec
    out.mkdir(parents=True, exist_ok=True)
    text = lean_text(mod)
    title = pretty_title(mod)
    boxes = PAPER_BOXES.get(mod, [])
    math = out / f"{leaf}_math.txt"
    if boxes:
        math.write_text(format_math(boxes), encoding="utf-8")
    elif math.exists():
        math.unlink()
    (out / f"{leaf}_aisummary.txt").write_text(summary_of(mod), encoding="utf-8")
    (out / f"{leaf}_ailean.txt").write_text(english_of(mod, text), encoding="utf-8")
    rel = lean_rel(mod)
    depth = "../" * 2
    lines = [f"# {title}", ""]
    if math.exists():
        lines += [f'@import "{leaf}_math.txt" {{code_block=false}}', ""]
    lines += [
        f'@import "{leaf}_aisummary.txt" {{code_block=false}}',
        "",
        f'@import "{leaf}_ailean.txt" {{code_block=false}}',
        "",
        f"**[{rel}]({GITHUB}{rel})**",
        "",
        f'@import "{depth}{rel}"',
        "",
    ]
    (out / f"{leaf}.md").write_text("\n".join(lines), encoding="utf-8")
    return title


def _dot_escape(s: str) -> str:
    return s.replace("\\", "\\\\").replace('"', '\\"')


def _dot_label(s: str, width: int = 26) -> str:
    words = s.split()
    lines: list[str] = []
    cur = ""
    for w in words:
        trial = f"{cur} {w}".strip()
        if len(trial) <= width:
            cur = trial
        else:
            if cur:
                lines.append(cur)
            cur = w
    if cur:
        lines.append(cur)
    return "\\n".join(_dot_escape(line) for line in lines) if lines else _dot_escape(s)


def run_dot_svg(dot_path: Path, svg_path: Path) -> None:
    subprocess.run(["/usr/bin/dot", "-Tsvg", "-o", str(svg_path), str(dot_path)], check=True)


def build_module_overview_svg() -> None:
    mods = ALL_MODULES
    lines = [
        "digraph Bargaining {",
        '  graph [rankdir=TD, bgcolor="white", pad="0.2", nodesep="0.30",',
        '         ranksep="0.40", size="7.2,8.5!"];',
        '  node [shape=box, style="rounded,filled", fillcolor="#ecfdf5",',
        '        color="#047857", fontname="Helvetica", fontsize=10,',
        '        fontcolor="#064e3b", margin="0.14,0.08", width=3.4];',
        '  edge [color="#64748b", arrowsize=0.7];',
        "",
    ]
    for m in mods:
        fill = "#f0f9ff" if m == "ROOT" else "#ecfdf5"
        col = "#0369a1" if m == "ROOT" else "#047857"
        fcol = "#0c4a6e" if m == "ROOT" else "#064e3b"
        lines.append(
            f'  "{m}" [label="{_dot_label(MODULE_GRAPH_LABELS[m], 38)}", '
            f'fillcolor="{fill}", color="{col}", fontcolor="{fcol}"];'
        )
    lines.append("")
    # Arrow A -> B means A imports B (Lean import graph).
    for m in mods:
        for d in sorted(set(imports_of(m))):
            if d in mods and d != m:
                lines.append(f'  "{m}" -> "{d}";')
    lines.append("}")
    dot = WRITEUP / "Bargaining.dot"
    svg = WRITEUP / "Bargaining.svg"
    dot.write_text("\n".join(lines) + "\n", encoding="utf-8")
    run_dot_svg(dot, svg)


def build_root_import_svg(sec: str) -> None:
    """Blueprint for the root barrel: its imports, from the Lean import graph."""
    lines = [
        f"digraph {sec} {{",
        '  graph [rankdir=TD, bgcolor="white", pad="0.18", nodesep="0.22",',
        '         ranksep="0.38", size="7.2,8.5!"];',
        '  node [shape=box, style="rounded,filled", fillcolor="#ecfdf5",',
        '        color="#047857", fontname="Helvetica", fontsize=9,',
        '        fontcolor="#064e3b", margin="0.10,0.06", width=2.2];',
        '  edge [color="#64748b", arrowsize=0.6];',
        "",
        f'  "ROOT" [label="{_dot_label(MODULE_GRAPH_LABELS["ROOT"], 30)}", '
        'fillcolor="#f0f9ff", color="#0369a1", fontcolor="#0c4a6e"];',
    ]
    for d in sorted(set(imports_of("ROOT"))):
        if d in ALL_MODULES:
            lines.append(f'  "{d}" [label="{_dot_label(MODULE_GRAPH_LABELS[d], 30)}"];')
            lines.append(f'  "ROOT" -> "{d}";')
    lines.append("}")
    dot = WRITEUP / f"{sec}.dot"
    svg = WRITEUP / f"{sec}.svg"
    dot.write_text("\n".join(lines) + "\n", encoding="utf-8")
    run_dot_svg(dot, svg)


def build_section_decl_svg(sec: str, mod: str) -> None:
    text = lean_text(mod)
    src_lines = text.splitlines()
    decls = lean_decls_of(text)
    labels = DECL_GRAPH_LABELS.get(mod, {})
    kept = [d for d in decls if d["key"] in labels]
    bodies: dict[str, str] = {}
    for idx, d in enumerate(decls):
        start = d["line"] - 1
        end = (decls[idx + 1]["line"] - 1) if idx + 1 < len(decls) else len(src_lines)
        bodies[d["key"]] = "\n".join(src_lines[start:end])

    kept_keys = [d["key"] for d in kept]
    short_re = {k: re.compile(rf"\b{re.escape(k.split('.')[-1])}\b") for k in kept_keys}
    edges: list[tuple[str, str]] = []
    for i, target in enumerate(kept_keys):
        body = bodies.get(target, "")
        after_head = body.split("\n", 1)[1] if "\n" in body else body
        head_after_name = body.split(target.split(".")[-1], 1)[-1]
        search_txt = head_after_name + "\n" + after_head
        for src in kept_keys[:i]:
            if short_re[src].search(search_txt):
                edges.append((src, target))

    main_pat = re.compile(r"counterexample|theorem")
    main_keys = {d["key"] for d in kept if d["kind"] == "theorem"}
    lines = [
        f"digraph {sec} {{",
        '  graph [rankdir=TD, bgcolor="white", pad="0.18", nodesep="0.22",',
        '         ranksep="0.38", pack=true, packmode="array_u3", size="7.2,8.5!"];',
        '  node [shape=box, style="rounded,filled", fillcolor="#ecfdf5",',
        '        color="#047857", fontname="Helvetica", fontsize=9,',
        '        fontcolor="#064e3b", margin="0.10,0.06", width=2.2];',
        '  edge [color="#64748b", arrowsize=0.6];',
        "",
    ]
    for k in kept_keys:
        if k in main_keys:
            style = 'fillcolor="#dcfce7", color="#15803d", fontcolor="#14532d", penwidth=1.6'
        else:
            style = 'fillcolor="#f0fdf4", color="#047857", fontcolor="#064e3b"'
        lines.append(f'  "{k}" [label="{_dot_label(labels[k], 26)}", {style}];')
    lines.append("")
    for u, v in edges:
        lines.append(f'  "{u}" -> "{v}";')
    lines.append("}")
    dot = WRITEUP / f"{sec}.dot"
    svg = WRITEUP / f"{sec}.svg"
    dot.write_text("\n".join(lines) + "\n", encoding="utf-8")
    run_dot_svg(dot, svg)


def write_barrel(sec: str, mods: list[str], titles: dict[str, str]) -> None:
    title = SECTION_TITLES[sec]
    lines = [f"# {title}", ""]
    blurb = SECTION_BLURBS.get(sec, "")
    if blurb:
        lines += [undouble_tex(blurb).strip(), ""]
    lines += [
        f'@import "{sec}.svg" {{code_block=false, caption="Declaration dependency graph for {title}"}}',
        "",
    ]
    for m in mods:
        lines.append(f"- [{titles[m]}]({sec}/{leaf_name(m)}.md)")
    lines.append("")
    (WRITEUP / f"{sec}.md").write_text("\n".join(lines), encoding="utf-8")


def main() -> int:
    build_module_overview_svg()
    for sec in SECTION_IDS:
        mods = SECTION_MODULES[sec]
        titles: dict[str, str] = {}
        for m in mods:
            titles[m] = write_leaf(sec, m)
        non_root = [m for m in mods if m != "ROOT"]
        if non_root:
            build_section_decl_svg(sec, non_root[0])
        else:
            build_root_import_svg(sec)
        write_barrel(sec, mods, titles)

    if MISSING_TRANSLATIONS:
        print("ERROR: missing translations:", MISSING_TRANSLATIONS, file=sys.stderr)
        return 1
    if STALE_TRANSLATIONS:
        print("ERROR: stale translations:", STALE_TRANSLATIONS, file=sys.stderr)
        return 1
    print(f"Scaffolded {len(SECTION_IDS)} sections, 7 module leaves, and {len(SECTION_IDS) + 1} Graphviz SVGs cleanly.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
