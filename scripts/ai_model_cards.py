"""Model-card registry for AI-assisted development acknowledgements.

Injected into narrative / TeX builds at:
  <!-- AI_MODEL_TOOL_BULLETS --> ... <!-- /AI_MODEL_TOOL_BULLETS -->
"""

from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class ModelCard:
    label: str
    cite_key: str
    tool_note: str
    bib_entry_type: str
    bib_fields: dict[str, str]


MODEL_CARDS: tuple[ModelCard, ...] = (
    ModelCard(
        label="Gemini 4 Neon",
        cite_key="ai-gemini-4-neon",
        tool_note=(
            "produced the initial single-file Lean 4 draft of ComparativeExpectations.lean "
            "(~3,500 lines) from the paper PDF prior to compilation and modularization."
        ),
        bib_entry_type="misc",
        bib_fields={
            "author": "{Google DeepMind}",
            "title": "Gemini 4 Neon",
            "howpublished": "Large language model",
            "year": "2026",
            "note": "Initial uncompiled single-file Lean 4 draft of ComparativeExpectations, 2026-12",
        },
    ),
    ModelCard(
        label="Grok Bot",
        cite_key="ai-grok-bot",
        tool_note=(
            "agent for Lake build setup, modularization into six modules, Lean 4 / Mathlib "
            "repair (resolving 126 errors, fixing the Fact 2.3(i)(b) sign error, and aligning "
            "Theorem 5.2 with the paper), statement verification, and author of the "
            "ComparativeExpectations writeup: the AI-paraphrase paper boxes citing Pedersen (2014), "
            "the mathematical-English summaries of every Lean declaration, and the md -> tex -> pdf pipeline."
        ),
        bib_entry_type="misc",
        bib_fields={
            "author": "{xAI} and {Anysphere, Inc.}",
            "title": "Grok Bot",
            "howpublished": "AI agent, \\url{https://cursor.com}",
            "year": "2026",
            "note": "Modularized, repaired, and verified the Lean 4 library and wrote the ComparativeExpectations report, 2026-12",
        },
    ),
)
