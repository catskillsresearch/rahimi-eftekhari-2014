module

public import Mathlib

@[expose] public section

namespace Bargaining

/-!
# Expected Utilities and Offer Scenarios (`Bargaining/ExpectedUtility.lean`)

Formalizes items `D7`, `D8`, `T10`, `T11`, `T12`, `D9`, `D10`, and `T13` from
`source_paraphrase.md`.
-/

/--
`D7`: Core component utility map u(b, r) = 2 - 4 * b^r.
Paraphrase: "Define the utility map u(b, r) = 2 - 4 b^r."
-/
noncomputable def utilBase (b r : ℝ) : ℝ :=
  ((2 : ℕ) : ℝ) - ((4 : ℕ) : ℝ) * b ^ r

/-- `D7`: Utility of success U_si(d, r) = u(1/2 - d/2, r). -/
noncomputable def utilSuccess (d r : ℝ) : ℝ :=
  utilBase (1 / ((2 : ℕ) : ℝ) - 1 / ((2 : ℕ) : ℝ) * d) r

/-- `D7`: Utility of failure U_fi(d, r) = u(1/2 + d/2, r). -/
noncomputable def utilFail (d r : ℝ) : ℝ :=
  utilBase (1 / ((2 : ℕ) : ℝ) + 1 / ((2 : ℕ) : ℝ) * d) r

/-- `D7`: Utility of status quo U_sq(r) = u(1/2, r). -/
noncomputable def utilStatusQuo (r : ℝ) : ℝ :=
  utilBase (1 / ((2 : ℕ) : ℝ)) r

/--
`D8` (Printed p. 1112): Printed base for U_bi using the product |x_i - μ| * |x_i - x_j| / Δ.
Paraphrase: "b_printed(x_i, x_j, μ, Δ) = 1/2 - 1/4 * (|x_i - μ| * |x_i - x_j|) / Δ."
-/
noncomputable def betterBasePrinted (xi xj μ span : ℝ) : ℝ :=
  1 / ((2 : ℕ) : ℝ) - 1 / ((4 : ℕ) : ℝ) * (|xi - μ| * |xi - xj| / span)

/--
`D8` (Refined): Dimensionless base for U_bi using the sum (|x_i - μ| + |x_i - x_j|) / Δ.
-/
noncomputable def betterBase (xi xj μ span : ℝ) : ℝ :=
  1 / ((2 : ℕ) : ℝ) - 1 / ((4 : ℕ) : ℝ) * ((|xi - μ| + |xi - xj|) / span)

/-- `D8` (Refined): Dimensionless base for U_wi using the sum (|x_i - μ| + |x_i - x_j|) / Δ. -/
noncomputable def worseBase (xi xj μ span : ℝ) : ℝ :=
  1 / ((2 : ℕ) : ℝ) + 1 / ((4 : ℕ) : ℝ) * ((|xi - μ| + |xi - xj|) / span)

/-- `D8` (Refined): Utility of improvement U_bi. -/
noncomputable def utilBetter (xi xj μ span r : ℝ) : ℝ :=
  utilBase (betterBase xi xj μ span) r

/-- `D8` (Refined): Utility of worsening U_wi. -/
noncomputable def utilWorse (xi xj μ span r : ℝ) : ℝ :=
  utilBase (worseBase xi xj μ span) r

/--
`T10` (Counterexample to printed U_bi base): The printed base can be strictly negative.
Paraphrase: "For x_min = 0, x_max = 4 (Δ = 4), x_i = 0, x_j = 4, μ = 4,
b_printed = -1/2 < 0, making real exponentiation by non-integer r ∈ [1/2, 2] ill-posed."
-/
theorem betterBasePrinted_neg_counterexample :
    betterBasePrinted 0 4 4 4 = -(1 / 2) ∧ betterBasePrinted 0 4 4 4 < 0 := by
  unfold betterBasePrinted
  norm_num

/-- `T11`: Refined improvement base lies in [0, 1/2]. -/
theorem betterBase_mem_Icc {xmin xmax xi xj μ : ℝ} (hspan : 0 < xmax - xmin)
    (hi : xmin ≤ xi ∧ xi ≤ xmax) (hj : xmin ≤ xj ∧ xj ≤ xmax) (hμ : xmin ≤ μ ∧ μ ≤ xmax) :
    0 ≤ betterBase xi xj μ (xmax - xmin) ∧ betterBase xi xj μ (xmax - xmin) ≤ 1 / 2 := by
  unfold betterBase
  have h1 : |xi - μ| ≤ xmax - xmin := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have h2 : |xi - xj| ≤ xmax - xmin := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hsum_nonneg : 0 ≤ (|xi - μ| + |xi - xj|) / (xmax - xmin) :=
    div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (le_of_lt hspan)
  have hsum_le : (|xi - μ| + |xi - xj|) / (xmax - xmin) ≤ 2 := by
    rw [div_le_iff₀ hspan]
    linarith
  constructor <;> linarith

/-- `T11`: Refined worsening base lies in [1/2, 1]. -/
theorem worseBase_mem_Icc {xmin xmax xi xj μ : ℝ} (hspan : 0 < xmax - xmin)
    (hi : xmin ≤ xi ∧ xi ≤ xmax) (hj : xmin ≤ xj ∧ xj ≤ xmax) (hμ : xmin ≤ μ ∧ μ ≤ xmax) :
    1 / 2 ≤ worseBase xi xj μ (xmax - xmin) ∧ worseBase xi xj μ (xmax - xmin) ≤ 1 := by
  unfold worseBase
  have h1 : |xi - μ| ≤ xmax - xmin := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have h2 : |xi - xj| ≤ xmax - xmin := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hsum_nonneg : 0 ≤ (|xi - μ| + |xi - xj|) / (xmax - xmin) :=
    div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (le_of_lt hspan)
  have hsum_le : (|xi - μ| + |xi - xj|) / (xmax - xmin) ≤ 2 := by
    rw [div_le_iff₀ hspan]
    linarith
  constructor <;> linarith

theorem utilBase_anti_b {b₁ b₂ r : ℝ} (hb₁ : 0 ≤ b₁) (h : b₁ ≤ b₂) (hr : 0 < r) :
    utilBase b₂ r ≤ utilBase b₁ r := by
  unfold utilBase
  push_cast
  have hp : b₁ ^ r ≤ b₂ ^ r := Real.rpow_le_rpow hb₁ h (le_of_lt hr)
  linarith

theorem utilBase_bounds {b r : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hr : 0 < r) :
    -2 ≤ utilBase b r ∧ utilBase b r ≤ 2 := by
  unfold utilBase
  push_cast
  have hp0 : 0 ≤ b ^ r := Real.rpow_nonneg hb0 r
  have hp1 : b ^ r ≤ 1 := Real.rpow_le_one hb0 hb1 (le_of_lt hr)
  constructor <;> linarith

/--
`T11`: Ordering and bounds of U_fi, U_sq, U_si.
Paraphrase: "For any r > 0 and d ∈ [0, 1], -2 ≤ U_fi(d, r) ≤ U_sq(r) ≤ U_si(d, r) ≤ 2."
-/
theorem util_ordering {d r : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hr : 0 < r) :
    -2 ≤ utilFail d r ∧ utilFail d r ≤ utilStatusQuo r ∧
    utilStatusQuo r ≤ utilSuccess d r ∧ utilSuccess d r ≤ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (utilBase_bounds (by linarith) (by linarith) hr).1
  · exact utilBase_anti_b (by norm_num) (by linarith) hr
  · exact utilBase_anti_b (by linarith) (by linarith) hr
  · exact (utilBase_bounds (by linarith) (by linarith) hr).2

/--
`T11`: Ordering and bounds of refined U_wi, U_sq, U_bi.
Paraphrase: "-2 ≤ U_wi ≤ U_sq(r) ≤ U_bi ≤ 2."
-/
theorem util_better_worse_ordering {xmin xmax xi xj μ r : ℝ} (hspan : 0 < xmax - xmin)
    (hi : xmin ≤ xi ∧ xi ≤ xmax) (hj : xmin ≤ xj ∧ xj ≤ xmax) (hμ : xmin ≤ μ ∧ μ ≤ xmax)
    (hr : 0 < r) :
    -2 ≤ utilWorse xi xj μ (xmax - xmin) r ∧
    utilWorse xi xj μ (xmax - xmin) r ≤ utilStatusQuo r ∧
    utilStatusQuo r ≤ utilBetter xi xj μ (xmax - xmin) r ∧
    utilBetter xi xj μ (xmax - xmin) r ≤ 2 := by
  have hb := betterBase_mem_Icc hspan hi hj hμ
  have hw := worseBase_mem_Icc hspan hi hj hμ
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (utilBase_bounds (by linarith) hw.2 hr).1
  · exact utilBase_anti_b (by norm_num) hw.1 hr
  · exact utilBase_anti_b hb.1 hb.2 hr
  · exact (utilBase_bounds hb.1 (by linarith) hr).2

/--
`T12`: Component utility is non-decreasing in the risk/security exponent r > 0.
Paraphrase: "For any base b ∈ [0, 1] and 0 < r_1 ≤ r_2, u(b, r_1) ≤ u(b, r_2)."
-/
theorem utilBase_mono_r {b r₁ r₂ : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hr₁ : 0 < r₁) (h : r₁ ≤ r₂) :
    utilBase b r₁ ≤ utilBase b r₂ := by
  unfold utilBase
  push_cast
  rcases eq_or_lt_of_le hb0 with rfl | hbpos
  · rw [Real.zero_rpow (ne_of_gt hr₁), Real.zero_rpow (ne_of_gt (lt_of_lt_of_le hr₁ h))]
  · have hp : b ^ r₂ ≤ b ^ r₁ := Real.rpow_le_rpow_of_exponent_ge hbpos hb1 h
    linarith

/-- `T12`: Risk-neutral status quo utility U_sq(1) = 0. -/
theorem utilStatusQuo_one : utilStatusQuo 1 = 0 := by
  unfold utilStatusQuo utilBase
  norm_num

/-- `T12`: Risk-neutral success utility U_si(d, 1) = 2d. -/
theorem utilSuccess_one (d : ℝ) : utilSuccess d 1 = 2 * d := by
  unfold utilSuccess utilBase
  rw [Real.rpow_one]
  ring

/-- `T12`: Risk-neutral failure utility U_fi(d, 1) = -2d. -/
theorem utilFail_one (d : ℝ) : utilFail d 1 = -(2 * d) := by
  unfold utilFail utilBase
  rw [Real.rpow_one]
  ring

/-- `T12`: Risk-neutral zero-sum symmetry U_si(d, 1) + U_fi(d, 1) = 0. -/
theorem utilSuccess_add_utilFail_one (d : ℝ) :
    utilSuccess d 1 + utilFail d 1 = 0 := by
  rw [utilSuccess_one, utilFail_one]
  ring

/--
`D9`: Game-tree expected utility E(U) (Eqs. 2–3).
Paraphrase: "E(U) = S_j (P U_si + (1 - P) U_fi) + (1 - S_j) U_si - Q U_sq -
(1 - Q) (T U_bi + (1 - T) U_wi)."
-/
def expectedUtility (Sj P Q T Usi Ufi Usq Ubi Uwi : ℝ) : ℝ :=
  Sj * (P * Usi + (1 - P) * Ufi) + (1 - Sj) * Usi -
  Q * Usq - (1 - Q) * (T * Ubi + (1 - T) * Uwi)

/--
`T13` (Part 1): Self-challenge under status quo has zero expected utility.
Paraphrase: "If d = 0 (i.e., x_i = x_j) and Q = 1, then E(U) = 0."
-/
theorem expectedUtility_self_statusQuo (Sj P T r Ubi Uwi : ℝ) :
    expectedUtility Sj P 1 T (utilSuccess 0 r) (utilFail 0 r) (utilStatusQuo r) Ubi Uwi = 0 := by
  unfold expectedUtility utilSuccess utilFail utilStatusQuo
  simp only [mul_zero, sub_zero, add_zero]
  ring

/--
`T13` (Part 2): Expected utility is monotonically non-decreasing in win probability P.
Paraphrase: "If S_j ≥ 0 and U_fi ≤ U_si, then E(U) is non-decreasing in P."
-/
theorem expectedUtility_mono_P {Sj P₁ P₂ Q T Usi Ufi Usq Ubi Uwi : ℝ}
    (hSj : 0 ≤ Sj) (hU : Ufi ≤ Usi) (hP : P₁ ≤ P₂) :
    expectedUtility Sj P₁ Q T Usi Ufi Usq Ubi Uwi ≤
    expectedUtility Sj P₂ Q T Usi Ufi Usq Ubi Uwi := by
  unfold expectedUtility
  have hdiff : 0 ≤ Sj * (Usi - Ufi) := mul_nonneg hSj (sub_nonneg.mpr hU)
  nlinarith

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
`D10`: Six-sector polar scenario classification of (e_i, e_j) ∈ ℝ². Because the paper leaves
Figure 3's mixed-sign sector boundaries unspecified, we adopt the modeling choice `e_i + e_j = 0`
to separate `compromise` from acquiescence, assigning equality (`e_i + e_j = 0`) to `compromise`.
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

/--
`T13` (Part 3): Swap symmetry of the six-sector scenario classification.
Paraphrase: "Swapping (e_i, e_j) ↦ (e_j, e_i) swaps iAcquiesces and jAcquiesces while
preserving conflict, stalemate, and compromise."
-/
theorem classifyScenario_swap (ei ej : ℝ) :
    classifyScenario ej ei = (classifyScenario ei ej).swap := by
  unfold classifyScenario
  by_cases hei : 0 < ei <;> by_cases hej : 0 < ej
  · simp [hei, hej, Scenario.swap]
  · have hej' : ej ≤ 0 := not_lt.mp hej
    have hni : ¬ ei ≤ 0 := not_le.mpr hei
    simp only [hei, hej, hej', hni, and_true, and_false, false_and, ↓reduceIte, add_comm ej ei]
    split_ifs <;> rfl
  · have hei' : ei ≤ 0 := not_lt.mp hei
    have hnj : ¬ ej ≤ 0 := not_le.mpr hej
    simp only [hei, hej, hei', hnj, and_true, and_false, false_and, ↓reduceIte, add_comm ej ei]
    split_ifs <;> rfl
  · have hei' : ei ≤ 0 := not_lt.mp hei
    have hej' : ej ≤ 0 := not_lt.mp hej
    simp [hei, hej, hei', hej', Scenario.swap]

end Bargaining
