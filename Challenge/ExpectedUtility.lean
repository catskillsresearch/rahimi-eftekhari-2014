module

public import Mathlib

@[expose] public section

namespace Preana

/-!
# Expected Utilities and Offer Scenarios (`Preana/ExpectedUtility.lean`)

Formalizes items `D7`, `D8`, `T10`, `T11`, `T12`, `D9`, `D10`, and `T13` from
`source_paraphrase.md`.
-/

/--
`D7`: Core component utility map u(b, r) = 2 - 4 * b^r.
Paraphrase: "Define the utility map u(b, r) = 2 - 4 b^r."
-/
noncomputable def utilBase (b r : ℝ) : ℝ :=
  2 - 4 * b ^ r

/-- `D7`: Utility of success U_si(d, r) = u(1/2 - d/2, r). -/
noncomputable def utilSuccess (d r : ℝ) : ℝ :=
  utilBase (1 / 2 - 1 / 2 * d) r

/-- `D7`: Utility of failure U_fi(d, r) = u(1/2 + d/2, r). -/
noncomputable def utilFail (d r : ℝ) : ℝ :=
  utilBase (1 / 2 + 1 / 2 * d) r

/-- `D7`: Utility of status quo U_sq(r) = u(1/2, r). -/
noncomputable def utilStatusQuo (r : ℝ) : ℝ :=
  utilBase (1 / 2) r

/--
`D8` (Printed p. 1112): Printed base for U_bi using the product |x_i - μ| * |x_i - x_j| / Δ.
Paraphrase: "b_printed(x_i, x_j, μ, Δ) = 1/2 - 1/4 * (|x_i - μ| * |x_i - x_j|) / Δ."
-/
noncomputable def betterBasePrinted (xi xj μ span : ℝ) : ℝ :=
  1 / 2 - 1 / 4 * (|xi - μ| * |xi - xj| / span)

/--
`D8` (Repaired): Dimensionless base for U_bi using the sum (|x_i - μ| + |x_i - x_j|) / Δ.
-/
noncomputable def betterBase (xi xj μ span : ℝ) : ℝ :=
  1 / 2 - 1 / 4 * ((|xi - μ| + |xi - xj|) / span)

/-- `D8` (Repaired): Dimensionless base for U_wi using the sum (|x_i - μ| + |x_i - x_j|) / Δ. -/
noncomputable def worseBase (xi xj μ span : ℝ) : ℝ :=
  1 / 2 + 1 / 4 * ((|xi - μ| + |xi - xj|) / span)

/-- `D8` (Repaired): Utility of improvement U_bi. -/
noncomputable def utilBetter (xi xj μ span r : ℝ) : ℝ :=
  utilBase (betterBase xi xj μ span) r

/-- `D8` (Repaired): Utility of worsening U_wi. -/
noncomputable def utilWorse (xi xj μ span r : ℝ) : ℝ :=
  utilBase (worseBase xi xj μ span) r

/--
`D9`: Game-tree expected utility E(U) (Eqs. 2–3).
Paraphrase: "E(U) = S_j (P U_si + (1 - P) U_fi) + (1 - S_j) U_si - Q U_sq -
(1 - Q) (T U_bi + (1 - T) U_wi)."
-/
def expectedUtility (Sj P Q T Usi Ufi Usq Ubi Uwi : ℝ) : ℝ :=
  Sj * (P * Usi + (1 - P) * Ufi) + (1 - Sj) * Usi -
  Q * Usq - (1 - Q) * (T * Ubi + (1 - T) * Uwi)

/--
`D10`: Five outcome types across the six polar sectors of Figure 3.
-/
inductive Scenario where
  | conflict
  | stalemate
  | compromise
  | jAcquiesces
  | iAcquiesces
  deriving DecidableEq, Repr

/--
`D10`: Six-sector polar scenario classification of (e_i, e_j) ∈ ℝ².
-/
noncomputable def classifyScenario (ei ej : ℝ) : Scenario :=
  if 0 < ei ∧ 0 < ej then .conflict
  else if ei ≤ 0 ∧ ej ≤ 0 then .stalemate
  else if 0 < ei ∧ ej ≤ 0 then
    if 0 ≤ ei + ej then .compromise else .jAcquiesces
  else
    if 0 ≤ ei + ej then .compromise else .iAcquiesces

/-- Swap players i and j in a Scenario. -/
def Scenario.swap : Scenario → Scenario
  | .conflict => .conflict
  | .stalemate => .stalemate
  | .compromise => .compromise
  | .jAcquiesces => .iAcquiesces
  | .iAcquiesces => .jAcquiesces


end Preana
