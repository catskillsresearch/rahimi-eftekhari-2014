module

public import Mathlib

@[expose] public section

namespace Bargaining

/-!
# Risk Normalization and Reinforcement Learning (`Bargaining/RiskLearning.lean`)

Formalizes items `D11`, `D12`, `T14`, `D13`, `D14`, and `T15` from
`source_paraphrase.md`.
-/

/--
`D11`: Normalized risk score R_i (Eq. 5).
Paraphrase: "R = (2 S_act - S_max - S_min) / (S_max - S_min)."
-/
noncomputable def riskScore (Sact Smax Smin : ℝ) : ℝ :=
  (((2 : ℕ) : ℝ) * Sact - Smax - Smin) / (Smax - Smin)

/--
`D12`: Security / risk exponent r_i (Eq. 6).
Paraphrase: "r(R) = (1 - R/3) / (1 + R/3)."
-/
noncomputable def riskFactor (R : ℝ) : ℝ :=
  (1 - R / ((3 : ℕ) : ℝ)) / (1 + R / ((3 : ℕ) : ℝ))

/--
`T14` (Part 1): Normalized risk score lies in [-1, 1].
Paraphrase: "Whenever S_min ≤ S_act ≤ S_max and S_min < S_max, -1 ≤ R ≤ 1."
-/
theorem riskScore_mem_Icc {Sact Smax Smin : ℝ}
    (hmin : Smin ≤ Sact) (hmax : Sact ≤ Smax) (hlt : Smin < Smax) :
    -1 ≤ riskScore Sact Smax Smin ∧ riskScore Sact Smax Smin ≤ 1 := by
  unfold riskScore
  push_cast
  have hpos : 0 < Smax - Smin := sub_pos.mpr hlt
  constructor
  · rw [le_div_iff₀ hpos]; linarith
  · rw [div_le_iff₀ hpos]; linarith

/-- `T14` (Part 2): Risk factor lies in [1/2, 2] for R ∈ [-1, 1]. -/
theorem riskFactor_mem_Icc {R : ℝ} (h1 : -1 ≤ R) (h2 : R ≤ 1) :
    1 / 2 ≤ riskFactor R ∧ riskFactor R ≤ 2 := by
  unfold riskFactor
  push_cast
  have hpos : 0 < 1 + R / 3 := by linarith
  constructor
  · rw [le_div_iff₀ hpos]; linarith
  · rw [div_le_iff₀ hpos]; linarith

/-- `T14` (Part 2): Exact endpoint and midpoint values of r(R). -/
theorem riskFactor_neg_one : riskFactor (-1) = 2 := by
  unfold riskFactor; norm_num

theorem riskFactor_zero : riskFactor 0 = 1 := by
  unfold riskFactor; norm_num

theorem riskFactor_one : riskFactor 1 = 1 / 2 := by
  unfold riskFactor; norm_num

/--
`T14` (Part 3): Strict antitonicity of r(R) on [-1, 1].
Paraphrase: "r is strictly decreasing on [-1, 1]: -1 ≤ R_1 < R_2 ≤ 1 ⟹ r(R_2) < r(R_1)."
-/
theorem riskFactor_strictAntiOn {R₁ R₂ : ℝ}
    (h1 : -1 ≤ R₁) (h2 : R₂ ≤ 1) (hlt : R₁ < R₂) :
    riskFactor R₂ < riskFactor R₁ := by
  unfold riskFactor
  push_cast
  have hd1 : 0 < 1 + R₁ / 3 := by linarith
  have hd2 : 0 < 1 + R₂ / 3 := by linarith
  rw [div_lt_div_iff₀ hd2 hd1]
  nlinarith

/--
`T14` (Part 4): Reciprocity r(-R) = (r(R))⁻¹ on [-1, 1].
-/
theorem riskFactor_neg {R : ℝ} (h1 : -1 ≤ R) (h2 : R ≤ 1) :
    riskFactor (-R) = (riskFactor R)⁻¹ := by
  unfold riskFactor
  push_cast
  rw [inv_div]
  have hnum : 1 - -R / 3 = 1 + R / 3 := by ring
  have hden : 1 + -R / 3 = 1 - R / 3 := by ring
  rw [hnum, hden]

/--
`D13`: Seven outcomes of an offer made by player i to player j (Section 3.2).
-/
inductive OfferOutcome where
  | noResponse
  | confrontationILoses
  | compromiseIMovesMore
  | iCapitulates
  | confrontationIWins
  | compromiseJMovesMore
  | jCapitulates
  deriving DecidableEq, Repr

/-- `D13`: Integer increment Δlearn ∈ {-3, -2, -1, 1, 2, 3} for each offer outcome. -/
def learnDelta : OfferOutcome → ℤ
  | .noResponse => -1
  | .confrontationILoses => -3
  | .compromiseIMovesMore => -2
  | .iCapitulates => -3
  | .confrontationIWins => 1
  | .compromiseJMovesMore => 2
  | .jCapitulates => 3

/-- `D13`: Single-round update of the learning matrix entry learn[i][j]. -/
def updateLearn (L : ℤ) (o : OfferOutcome) : ℤ :=
  L + learnDelta o

/--
`D14`: Reinforcement-learning risk update (Eq. 7).
Paraphrase: "r'_{ij} = r_{ij} + β * S_i * L."
-/
def updateRisk (r β Si : ℝ) (L : ℤ) : ℝ :=
  r + β * Si * (L : ℝ)

/-- `T15` (Part 1): Positive learn entry strictly increases r when β > 0 and S_i > 0. -/
theorem updateRisk_gt_of_pos {r β Si : ℝ} {L : ℤ}
    (hβ : 0 < β) (hS : 0 < Si) (hL : 0 < L) :
    r < updateRisk r β Si L := by
  unfold updateRisk
  have hL' : (0 : ℝ) < (L : ℝ) := Int.cast_pos.mpr hL
  nlinarith [mul_pos hβ hS]

/-- `T15` (Part 1): Negative learn entry strictly decreases r when β > 0 and S_i > 0. -/
theorem updateRisk_lt_of_neg {r β Si : ℝ} {L : ℤ}
    (hβ : 0 < β) (hS : 0 < Si) (hL : L < 0) :
    updateRisk r β Si L < r := by
  unfold updateRisk
  have hL' : (L : ℝ) < 0 := Int.cast_lt_zero.mpr hL
  nlinarith [mul_pos hβ hS]

/-- `T15` (Part 1): Indifferent player (S_i = 0) does not update r. -/
theorem updateRisk_salience_zero (r β : ℝ) (L : ℤ) :
    updateRisk r β 0 L = r := by
  unfold updateRisk
  ring

/-- Iterated RL risk update over k rounds with constant outcome o (starting from L = 0). -/
def iterateRisk (r β Si : ℝ) (o : OfferOutcome) : ℕ → (ℝ × ℤ)
  | 0 => (r, 0)
  | k + 1 =>
    let (rk, Lk) := iterateRisk r β Si o k
    let L' := updateLearn Lk o
    (updateRisk rk β Si L', L')

/--
`T15` (Part 2): At the paper's default β = 1/100, S_i = 1, r_0 = 1/2, even a single
no-response round (L = -1) pushes r below 1/2.
-/
theorem updateRisk_default_escapes_below_half :
    updateRisk (1 / 2) (1 / 100) 1 (-1) = 49 / 100 ∧
    updateRisk (1 / 2) (1 / 100) 1 (-1) < 1 / 2 := by
  unfold updateRisk
  norm_num

/--
`T15` (Part 2): For any β > 0, S_i > 0, and initial r, sufficiently negative L pushes
updateRisk strictly below 0 (and hence out of [1/2, 2]).
-/
theorem updateRisk_escapes_below_zero {r β Si : ℝ} (hβ : 0 < β) (hS : 0 < Si) :
    ∃ L : ℤ, L < 0 ∧ updateRisk r β Si L < 0 := by
  have hpos : 0 < β * Si := mul_pos hβ hS
  obtain ⟨m, hm⟩ := exists_nat_gt (max 0 (r / (β * Si)))
  refine ⟨-(m : ℤ) - 1, by omega, ?_⟩
  unfold updateRisk
  have hm1 : r / (β * Si) < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
  have hm2 : r < (m : ℝ) * (β * Si) := (div_lt_iff₀ hpos).mp hm1
  push_cast
  nlinarith

/--
`T15` (Part 2): For any β > 0, S_i > 0, and initial r, sufficiently positive L pushes
updateRisk strictly above 2 (out of [1/2, 2]).
-/
theorem updateRisk_escapes_above_two {r β Si : ℝ} (hβ : 0 < β) (hS : 0 < Si) :
    ∃ L : ℤ, 0 < L ∧ 2 < updateRisk r β Si L := by
  have hpos : 0 < β * Si := mul_pos hβ hS
  obtain ⟨m, hm⟩ := exists_nat_gt (max 0 ((2 - r) / (β * Si)))
  refine ⟨(m : ℤ) + 1, by omega, ?_⟩
  unfold updateRisk
  have hm1 : (2 - r) / (β * Si) < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
  have hm2 : 2 - r < (m : ℝ) * (β * Si) := (div_lt_iff₀ hpos).mp hm1
  push_cast
  nlinarith

/-! ## Extensions beyond the paper (X2): repeated-outcome trajectory and clamped update -/

/-- Learning entry after k rounds of the same outcome, starting from zero learning. -/
def learnAfter (o : OfferOutcome) (k : ℕ) : ℤ :=
  (k : ℤ) * learnDelta o

/--
X2: Trajectory of the Eq. 7 update from zero learning under the repeated outcome o.
One round adds β S_i times the learning entry after that round.
-/
noncomputable def riskTrajectory (r β Si : ℝ) (o : OfferOutcome) : ℕ → ℝ
  | 0 => r
  | k + 1 => updateRisk (riskTrajectory r β Si o k) β Si (learnAfter o (k + 1))

/-- X2: robust update, the Eq. 7 update clamped to [1/2, 2]. -/
noncomputable def updateRiskClamped (r β Si : ℝ) (L : ℤ) : ℝ :=
  max (1 / ((2 : ℕ) : ℝ)) (min ((2 : ℕ) : ℝ) (updateRisk r β Si L))

/-- X2: trajectory of the clamped update under a repeated outcome, from zero learning. -/
noncomputable def riskTrajectoryClamped (r β Si : ℝ) (o : OfferOutcome) : ℕ → ℝ
  | 0 => r
  | k + 1 => updateRiskClamped (riskTrajectoryClamped r β Si o k) β Si (learnAfter o (k + 1))

/-! ## Extensions beyond the paper (X7): robust learning update -/

/--
X7: robust learning entry. The learning entry, an integer, clamped to [-1, 1];
0 means no information.
-/
noncomputable def learnRobust (L : ℤ) : ℝ := max (-1) (min 1 (L : ℝ))

/-- X7 (b): the robust learning entry lies in [-1, 1] for every integer learning value. -/
theorem learnRobust_mem (L : ℤ) : -1 ≤ learnRobust L ∧ learnRobust L ≤ 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- X7 (a): the robust learning entry equals L when L ∈ [-1, 1]. -/
theorem learnRobust_eq {L : ℤ} (h1 : -1 ≤ (L : ℝ)) (h2 : (L : ℝ) ≤ 1) :
    learnRobust L = (L : ℝ) :=
  by unfold learnRobust; rw [min_eq_right h2, max_eq_right h1]

/--
X7: robust learning update. The Eq. 7 update with the learning entry clamped to [-1, 1]
and the result clamped to [1/2, 2].
-/
noncomputable def updateRiskRobust (r β Si : ℝ) (L : ℤ) : ℝ :=
  max (1 / ((2 : ℕ) : ℝ)) (min ((2 : ℕ) : ℝ) (r + β * Si * learnRobust L))

/-- X7 (b): the robust learning update lies in [1/2, 2] for every r, β, S_i and L, including β outside (0, 1) and L outside [-1, 1]. -/
theorem updateRiskRobust_mem_Icc (r β Si : ℝ) (L : ℤ) :
    1 / ((2 : ℕ) : ℝ) ≤ updateRiskRobust r β Si L ∧
      updateRiskRobust r β Si L ≤ ((2 : ℕ) : ℝ) :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- X7 (a): if L ∈ [-1, 1] and the Eq. 7 result lies in [1/2, 2], the robust update equals Eq. 7. -/
theorem updateRiskRobust_eq_updateRisk {r β Si : ℝ} {L : ℤ}
    (h1 : -1 ≤ (L : ℝ)) (h2 : (L : ℝ) ≤ 1)
    (hlo : 1 / ((2 : ℕ) : ℝ) ≤ updateRisk r β Si L) (hhi : updateRisk r β Si L ≤ ((2 : ℕ) : ℝ)) :
    updateRiskRobust r β Si L = updateRisk r β Si L := by
  unfold updateRiskRobust
  rw [learnRobust_eq h1 h2]
  unfold updateRisk at hlo hhi ⊢
  rw [min_eq_right hhi, max_eq_right hlo]

/-- X7: trajectory of the robust learning update under a repeated outcome, from zero learning. -/
noncomputable def riskTrajectoryRobust (r β Si : ℝ) (o : OfferOutcome) : ℕ → ℝ
  | 0 => r
  | k + 1 => updateRiskRobust (riskTrajectoryRobust r β Si o k) β Si (learnAfter o (k + 1))

/-- X7 (b): after every round k ≥ 1 the robust trajectory lies in [1/2, 2], for every r, β, S_i and outcome. -/
theorem riskTrajectoryRobust_mem_Icc (r β Si : ℝ) (o : OfferOutcome) (k : ℕ) :
    1 / ((2 : ℕ) : ℝ) ≤ riskTrajectoryRobust r β Si o (k + 1) ∧
      riskTrajectoryRobust r β Si o (k + 1) ≤ ((2 : ℕ) : ℝ) :=
  updateRiskRobust_mem_Icc _ _ _ _

end Bargaining
