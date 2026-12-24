module

public import Bargaining.Basic
public import Bargaining.Probabilities
public import Bargaining.ExpectedUtility
public import Bargaining.RiskLearning
public import Bargaining.CaseStudies
public import Bargaining.Extensions

@[expose] public section

open scoped BigOperators Classical

namespace Bargaining

/-!
# Offer-Scenario Decisions, Rule Divergence, and Reachable Trajectories (`Bargaining/Decisions.lean`)

Extends the formalization beyond the paper with four decision-level results:
1. Offer-scenario selection and when the refined win probability changes the selected scenario,
   including concrete instances from Case Studies 2 and 3.
2. Non-vacuous empty-profile coverage via position-based win probability.
3. Exact divergence characterization between Preana's aggregate-distance voting rule and
   weighted majority on the line, with a 3-player tightness example.
4. Endogenous multi-round bargaining and learning dynamics: risk-inversion theorem,
   reachable escape from `[1/2, 2]` and below `0`, and scenario-level impact of clamping,
   instantiated at Case Study 3 parameters with `β = 0.01`.
-/

/-! ## 1. Offer-Scenario Selection and Impact of the Probability Refinement -/

/--
Preana's expected utility for player `i` challenging player `j` with win probability `P`,
status-quo probability `Q`, risk factor `r`, issue span `span`, and median `μ`.
-/
noncomputable def playerEU {n : ℕ} (p : Profile n) (span μ Q r P : ℝ) (i j : Fin n) : ℝ :=
  let d := |p.pos i - p.pos j| / span
  expectedUtility (p.sal j) P Q (probPositiveChange (p.pos i) (p.pos j) μ)
    (utilSuccess d r) (utilFail d r) (utilStatusQuo r)
    (utilBetter (p.pos i) (p.pos j) μ span r)
    (utilWorse (p.pos i) (p.pos j) μ span r)

/--
Six-sector offer-scenario selection for pair `(i, j)` using `classifyScenario` (which models Figure 3's unspecified mixed-sign sector boundaries via `e_i + e_j = 0`, assigning equality to `compromise`)
under win probabilities `Pij`, `Pji`, status-quo probabilities `Qi`, `Qj`, and risk factors `ri`, `rj`.
-/
noncomputable def offerScenario {n : ℕ} (p : Profile n) (span μ Qi Qj ri rj Pij Pji : ℝ)
    (i j : Fin n) : Scenario :=
  classifyScenario (playerEU p span μ Qi ri Pij i j) (playerEU p span μ Qj rj Pji j i)

/-- Offer scenario selected using the paper's printed Eq. (4) win probability. -/
noncomputable def offerScenarioPrinted {n : ℕ} (p : Profile n) (span μ Qi Qj ri rj : ℝ)
    (i j : Fin n) : Scenario :=
  offerScenario p span μ Qi Qj ri rj (probSuccessPrinted p i j) (probSuccessPrinted p j i) i j

/-- Offer scenario selected using the refined Eq. (4) win probability (`∑ |a_k|` denominator). -/
noncomputable def offerScenarioRefined {n : ℕ} (p : Profile n) (span μ Qi Qj ri rj : ℝ)
    (i j : Fin n) : Scenario :=
  offerScenario p span μ Qi Qj ri rj (probSuccess p i j) (probSuccess p j i) i j

/-- Win-probability threshold `P*` at which `expectedUtility` crosses zero. -/
noncomputable def euProbThreshold (Sj Q T Usi Ufi Usq Ubi Uwi : ℝ) : ℝ :=
  -(expectedUtility Sj 0 Q T Usi Ufi Usq Ubi Uwi) / (Sj * (Usi - Ufi))

/--
Flipping the sign of `e_i` strictly across zero always changes the classified scenario,
for any opponent utility `e_j`.
-/
theorem classifyScenario_ne_of_sign_flip {ei₁ ei₂ ej : ℝ}
    (h : (0 < ei₁ ∧ ei₂ ≤ 0) ∨ (ei₁ ≤ 0 ∧ 0 < ei₂)) :
    classifyScenario ei₁ ej ≠ classifyScenario ei₂ ej := by
  unfold classifyScenario
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_cases hej : 0 < ej
    · have hni₂ : ¬ 0 < ei₂ := not_lt.mpr h2
      have hnj : ¬ ej ≤ 0 := not_le.mpr hej
      simp only [h1, hej, h2, hni₂, hnj, and_true, and_false, false_and, ↓reduceIte]
      split_ifs <;> decide
    · have hej' : ej ≤ 0 := not_lt.mp hej
      have hni₁ : ¬ ei₁ ≤ 0 := not_le.mpr h1
      have hni₂ : ¬ 0 < ei₂ := not_lt.mpr h2
      simp only [h1, hej, hej', h2, hni₁, hni₂, and_true, and_false, false_and, ↓reduceIte]
      split_ifs <;> decide
  · by_cases hej : 0 < ej
    · have hni₁ : ¬ 0 < ei₁ := not_lt.mpr h1
      have hnj : ¬ ej ≤ 0 := not_le.mpr hej
      simp only [h1, hej, h2, hni₁, hnj, and_true, and_false, false_and, ↓reduceIte]
      split_ifs <;> decide
    · have hej' : ej ≤ 0 := not_lt.mp hej
      have hni₂ : ¬ ei₂ ≤ 0 := not_le.mpr h2
      have hni₁ : ¬ 0 < ei₁ := not_lt.mpr h1
      simp only [h1, hej, hej', h2, hni₁, hni₂, and_true, and_false, false_and, ↓reduceIte]
      split_ifs <;> decide

/-- Exact threshold characterization: `E(U)(P) > 0 ↔ P > P*` whenever `S_j > 0` and `U_fi < U_si`. -/
theorem expectedUtility_pos_iff_gt_threshold {Sj P Q T Usi Ufi Usq Ubi Uwi : ℝ}
    (hSj : 0 < Sj) (hU : Ufi < Usi) :
    0 < expectedUtility Sj P Q T Usi Ufi Usq Ubi Uwi ↔
      euProbThreshold Sj Q T Usi Ufi Usq Ubi Uwi < P := by
  have hm : 0 < Sj * (Usi - Ufi) := mul_pos hSj (sub_pos.mpr hU)
  have hlin : expectedUtility Sj P Q T Usi Ufi Usq Ubi Uwi =
      expectedUtility Sj 0 Q T Usi Ufi Usq Ubi Uwi + P * (Sj * (Usi - Ufi)) := by
    unfold expectedUtility
    ring
  rw [hlin, euProbThreshold, div_lt_iff₀ hm]
  constructor <;> intro h <;> linarith

/--
Out-of-range challenge theorem: if `E(U)(1) ≤ 0` (so no valid probability `P ∈ [0, 1]` yields
positive expected utility), then any out-of-range `P_bad > P*` produces positive expected
utility and selects a strictly different scenario from every valid `P_valid ∈ [0, 1]`.
-/
theorem challenge_of_prob_gt_one {Sj P_bad P_valid Q T Usi Ufi Usq Ubi Uwi ej : ℝ}
    (hSj : 0 < Sj) (hU : Ufi < Usi)
    (hno : expectedUtility Sj 1 Q T Usi Ufi Usq Ubi Uwi ≤ 0)
    (hvalid : P_valid ≤ 1)
    (hbad : euProbThreshold Sj Q T Usi Ufi Usq Ubi Uwi < P_bad) :
    1 < P_bad ∧
    expectedUtility Sj P_valid Q T Usi Ufi Usq Ubi Uwi ≤ 0 ∧
    0 < expectedUtility Sj P_bad Q T Usi Ufi Usq Ubi Uwi ∧
    classifyScenario (expectedUtility Sj P_bad Q T Usi Ufi Usq Ubi Uwi) ej ≠
      classifyScenario (expectedUtility Sj P_valid Q T Usi Ufi Usq Ubi Uwi) ej := by
  have hpos : 0 < expectedUtility Sj P_bad Q T Usi Ufi Usq Ubi Uwi :=
    (expectedUtility_pos_iff_gt_threshold hSj hU).mpr hbad
  have hval_le : expectedUtility Sj P_valid Q T Usi Ufi Usq Ubi Uwi ≤ 0 :=
    le_trans (expectedUtility_mono_P (le_of_lt hSj) (le_of_lt hU) hvalid) hno
  have hthr_ge : 1 ≤ euProbThreshold Sj Q T Usi Ufi Usq Ubi Uwi := by
    by_contra hlt
    push Not at hlt
    have h1 := (expectedUtility_pos_iff_gt_threshold hSj hU).mpr hlt
    linarith
  exact ⟨lt_of_le_of_lt hthr_ge hbad, hval_le, hpos,
    classifyScenario_ne_of_sign_flip (Or.inl ⟨hpos, hval_le⟩)⟩

/--
Whenever both positive and negative net-support sums are strictly positive and the positive
sum exceeds the negative sum, the printed Eq. (4) probability exceeds `1` in one direction
and is negative in the reverse direction, while the refined probability stays in `(1/2, 1)`.
-/
theorem probSuccessPrinted_out_of_unit_of_mixed_support {n : ℕ} (p : Profile n) (i j : Fin n)
    (hneg : 0 < ∑ k ∈ Finset.univ.filter (fun k => netSupport p i j k < 0), (-netSupport p i j k))
    (hgt : (∑ k ∈ Finset.univ.filter (fun k => netSupport p i j k < 0), (-netSupport p i j k)) <
      ∑ k ∈ Finset.univ.filter (fun k => 0 < netSupport p i j k), netSupport p i j k) :
    1 < probSuccessPrinted p i j ∧ probSuccessPrinted p j i < 0 ∧
      1 / ((2 : ℕ) : ℝ) < probSuccess p i j ∧ probSuccess p i j < 1 := by
  set posSum := ∑ k ∈ Finset.univ.filter (fun k => 0 < netSupport p i j k), netSupport p i j k
  set negSum := ∑ k ∈ Finset.univ.filter (fun k => netSupport p i j k < 0), (-netSupport p i j k)
  have hden_eq : (∑ k : Fin n, netSupport p i j k) = posSum - negSum := by
    have h1 : (∑ k : Fin n, netSupport p i j k) =
        (∑ k ∈ Finset.univ.filter (fun k => 0 < netSupport p i j k), netSupport p i j k) +
        (∑ k ∈ Finset.univ.filter (fun k => ¬ 0 < netSupport p i j k), netSupport p i j k) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have h2 : (∑ k ∈ Finset.univ.filter (fun k => ¬ 0 < netSupport p i j k), netSupport p i j k) =
        ∑ k ∈ Finset.univ.filter (fun k => netSupport p i j k < 0), netSupport p i j k := by
      refine (Finset.sum_subset (fun k hk => ?_) (fun k hk hnk => ?_)).symm
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        linarith
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk hnk
        linarith
    rw [h1, h2]
    have h3 : negSum = -(∑ k ∈ Finset.univ.filter (fun k => netSupport p i j k < 0), netSupport p i j k) := by
      simp only [negSum, Finset.sum_neg_distrib]
    linarith
  have habs_eq : (∑ k : Fin n, |netSupport p i j k|) = posSum + negSum := by
    have h1 : (∑ k : Fin n, |netSupport p i j k|) =
        (∑ k ∈ Finset.univ.filter (fun k => 0 < netSupport p i j k), |netSupport p i j k|) +
        (∑ k ∈ Finset.univ.filter (fun k => ¬ 0 < netSupport p i j k), |netSupport p i j k|) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hp : (∑ k ∈ Finset.univ.filter (fun k => 0 < netSupport p i j k), |netSupport p i j k|) = posSum := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact abs_of_pos hk
    have hn : (∑ k ∈ Finset.univ.filter (fun k => ¬ 0 < netSupport p i j k), |netSupport p i j k|) = negSum := by
      have hsub : (∑ k ∈ Finset.univ.filter (fun k => ¬ 0 < netSupport p i j k), |netSupport p i j k|) =
          ∑ k ∈ Finset.univ.filter (fun k => netSupport p i j k < 0), |netSupport p i j k| := by
        refine (Finset.sum_subset (fun k hk => ?_) (fun k hk hnk => ?_)).symm
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; linarith
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk hnk
          have h0 : netSupport p i j k = 0 := by linarith
          rw [h0, abs_zero]
      rw [hsub]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact abs_of_neg hk
    rw [h1, hp, hn]
  have hrev_num : (∑ k ∈ Finset.univ.filter (fun k => 0 < netSupport p j i k), netSupport p j i k) = negSum := by
    have hfilt : Finset.univ.filter (fun k => 0 < netSupport p j i k) =
        Finset.univ.filter (fun k => netSupport p i j k < 0) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, netSupport_antisymm p j i k]
      constructor <;> intro h <;> linarith
    rw [hfilt]
    refine Finset.sum_congr rfl fun k _ => netSupport_antisymm p j i k
  have hrev_den : (∑ k : Fin n, netSupport p j i k) = -(posSum - negSum) := by
    have : (∑ k : Fin n, netSupport p j i k) = -(∑ k : Fin n, netSupport p i j k) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => netSupport_antisymm p j i k
    rw [this, hden_eq]
  have hdiff_pos : 0 < posSum - negSum := sub_pos.mpr hgt
  have hsum_pos : 0 < posSum + negSum := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold probSuccessPrinted; rw [hden_eq, one_lt_div hdiff_pos]; linarith
  · unfold probSuccessPrinted; rw [hrev_num, hrev_den, div_neg_iff]
    exact Or.inl ⟨hneg, by linarith⟩
  · unfold probSuccess; rw [habs_eq, div_lt_div_iff₀ (by norm_num) hsum_pos]; push_cast; linarith
  · unfold probSuccess; rw [habs_eq, div_lt_one hsum_pos]; linarith

/-! ### Concrete Case-Study Instances of Decision Impact -/

/-- Case Study 2 (Table 3, EU Emission Standards, 10 players) as a `Profile 10`. -/
noncomputable def cs2Profile : Profile 10 where
  pos := ![((4 : ℕ) : ℝ), ((7 : ℕ) : ℝ), ((4 : ℕ) : ℝ), ((4 : ℕ) : ℝ), ((10 : ℕ) : ℝ),
           ((10 : ℕ) : ℝ), ((10 : ℕ) : ℝ), ((7 : ℕ) : ℝ), ((4 : ℕ) : ℝ), ((7 : ℕ) : ℝ)]
  cap := ![((8 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), ((8 : ℕ) : ℝ) / ((100 : ℕ) : ℝ),
           ((3 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), ((16 : ℕ) : ℝ) / ((100 : ℕ) : ℝ),
           ((16 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), ((16 : ℕ) : ℝ) / ((100 : ℕ) : ℝ),
           ((16 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), ((5 : ℕ) : ℝ) / ((100 : ℕ) : ℝ),
           ((5 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), ((8 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)]
  sal := ![((80 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), ((40 : ℕ) : ℝ) / ((100 : ℕ) : ℝ),
           ((20 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), ((80 : ℕ) : ℝ) / ((100 : ℕ) : ℝ),
           ((60 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), ((60 : ℕ) : ℝ) / ((100 : ℕ) : ℝ),
           ((90 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), ((10 : ℕ) : ℝ) / ((100 : ℕ) : ℝ),
           1, ((70 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)]
  cap_nonneg := by intro i; fin_cases i <;> norm_num
  sal_nonneg := by intro i; fin_cases i <;> norm_num
  sal_le_one := by intro i; fin_cases i <;> norm_num

/--
Case Study 2 (Belgium [row 1: cap 0.08, pos 7, sal 0.40] vs France [row 4: cap 0.16, pos 10, sal 0.60],
`Q = 1`, `r = 1`): summing Eq. (4) over all 10 players gives printed win probabilities
`341/5 = 68.2` and `-336/5 = -67.2`, which yield `e_i = 81.64`, `e_j = -53.56` (`e_i + e_j = 28.08 ≥ 0`)
and select `compromise` under the `e_i + e_j = 0` boundary convention, whereas the refined
probabilities `341/677` and `336/677` yield positive expected utilities for both players and select `conflict`.
-/
theorem cs2_belgium_france_scenario_flip :
    probSuccessPrinted cs2Profile 1 4 = ((341 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) ∧
    probSuccess cs2Profile 1 4 = ((341 : ℕ) : ℝ) / ((677 : ℕ) : ℝ) ∧
    offerScenarioPrinted cs2Profile ((6 : ℕ) : ℝ) ((7 : ℕ) : ℝ) 1 1 1 1 1 4 = Scenario.compromise ∧
    offerScenarioRefined cs2Profile ((6 : ℕ) : ℝ) ((7 : ℕ) : ℝ) 1 1 1 1 1 4 = Scenario.conflict ∧
    offerScenarioPrinted cs2Profile ((6 : ℕ) : ℝ) ((7 : ℕ) : ℝ) 1 1 1 1 1 4 ≠
      offerScenarioRefined cs2Profile ((6 : ℕ) : ℝ) ((7 : ℕ) : ℝ) 1 1 1 1 1 4 := by
  have hpp14 : probSuccessPrinted cs2Profile 1 4 = ((341 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) := by
    unfold probSuccessPrinted netSupport Profile.weight
    rw [Finset.sum_filter]
    simp only [Fin.sum_univ_succ, Fin.isValue, cs2Profile,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    norm_num
  have hpp41 : probSuccessPrinted cs2Profile 4 1 = -(((336 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) := by
    unfold probSuccessPrinted netSupport Profile.weight
    rw [Finset.sum_filter]
    simp only [Fin.sum_univ_succ, Fin.isValue, cs2Profile,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    norm_num
  have hpr14 : probSuccess cs2Profile 1 4 = ((341 : ℕ) : ℝ) / ((677 : ℕ) : ℝ) := by
    unfold probSuccess netSupport Profile.weight
    rw [Finset.sum_filter]
    simp only [Fin.sum_univ_succ, Fin.isValue, cs2Profile,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    norm_num
  have hpr41 : probSuccess cs2Profile 4 1 = ((336 : ℕ) : ℝ) / ((677 : ℕ) : ℝ) := by
    unfold probSuccess netSupport Profile.weight
    rw [Finset.sum_filter]
    simp only [Fin.sum_univ_succ, Fin.isValue, cs2Profile,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    norm_num
  have hscP : offerScenarioPrinted cs2Profile ((6 : ℕ) : ℝ) ((7 : ℕ) : ℝ) 1 1 1 1 1 4 =
      Scenario.compromise := by
    unfold offerScenarioPrinted offerScenario playerEU classifyScenario expectedUtility
    rw [hpp14, hpp41]
    simp only [utilSuccess_one, utilFail_one, utilStatusQuo_one,
      cs2Profile, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons]
    norm_num
  have hscR : offerScenarioRefined cs2Profile ((6 : ℕ) : ℝ) ((7 : ℕ) : ℝ) 1 1 1 1 1 4 =
      Scenario.conflict := by
    unfold offerScenarioRefined offerScenario playerEU classifyScenario expectedUtility
    rw [hpr14, hpr41]
    simp only [utilSuccess_one, utilFail_one, utilStatusQuo_one,
      cs2Profile, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons]
    norm_num
  refine ⟨hpp14, hpr14, hscP, hscR, ?_⟩
  rw [hscP, hscR]; decide

/-- Case Study 3 (Table 4, Iran 2013 Presidential Election, 8 players) as a `Profile 8`. -/
noncomputable def cs3Profile : Profile 8 where
  pos := ![1, ((2 : ℕ) : ℝ), ((4 : ℕ) : ℝ), ((4 : ℕ) : ℝ),
           ((5 : ℕ) : ℝ), ((5 : ℕ) : ℝ), ((8 : ℕ) : ℝ), ((10 : ℕ) : ℝ)]
  cap := ![((24 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), ((8 : ℕ) : ℝ) / ((100 : ℕ) : ℝ),
           ((1 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), ((20 : ℕ) : ℝ) / ((100 : ℕ) : ℝ),
           ((64 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), ((7 : ℕ) : ℝ) / ((100 : ℕ) : ℝ),
           ((21 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), ((30 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)]
  sal := ![((70 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), 1, 1, ((60 : ℕ) : ℝ) / ((100 : ℕ) : ℝ),
           1, ((25 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), 1, ((70 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)]
  cap_nonneg := by intro i; fin_cases i <;> norm_num
  sal_nonneg := by intro i; fin_cases i <;> norm_num
  sal_le_one := by intro i; fin_cases i <;> norm_num

/--
Case Study 3 (Ghalibaf vs Jalili, `Q = 1`, `r = 1`): the printed Eq. (4) win probabilities
select `jAcquiesces`, whereas the refined probabilities `2285/2701` and `416/2701`
select `compromise`.
-/
theorem cs3_ghalibaf_jalili_scenario_flip :
    probSuccess cs3Profile 4 0 = ((2285 : ℕ) : ℝ) / ((2701 : ℕ) : ℝ) ∧
    offerScenarioPrinted cs3Profile ((9 : ℕ) : ℝ) ((5 : ℕ) : ℝ) 1 1 1 1 4 0 = Scenario.jAcquiesces ∧
    offerScenarioRefined cs3Profile ((9 : ℕ) : ℝ) ((5 : ℕ) : ℝ) 1 1 1 1 4 0 = Scenario.compromise ∧
    offerScenarioPrinted cs3Profile ((9 : ℕ) : ℝ) ((5 : ℕ) : ℝ) 1 1 1 1 4 0 ≠
      offerScenarioRefined cs3Profile ((9 : ℕ) : ℝ) ((5 : ℕ) : ℝ) 1 1 1 1 4 0 := by
  have hpp40 : probSuccessPrinted cs3Profile 4 0 = ((2285 : ℕ) : ℝ) / ((1869 : ℕ) : ℝ) := by
    unfold probSuccessPrinted netSupport Profile.weight
    rw [Finset.sum_filter]
    simp only [Fin.sum_univ_succ, Fin.isValue, cs3Profile,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    norm_num
  have hpp04 : probSuccessPrinted cs3Profile 0 4 = -(((416 : ℕ) : ℝ) / ((1869 : ℕ) : ℝ)) := by
    unfold probSuccessPrinted netSupport Profile.weight
    rw [Finset.sum_filter]
    simp only [Fin.sum_univ_succ, Fin.isValue, cs3Profile,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    norm_num
  have hpr40 : probSuccess cs3Profile 4 0 = ((2285 : ℕ) : ℝ) / ((2701 : ℕ) : ℝ) := by
    unfold probSuccess netSupport Profile.weight
    rw [Finset.sum_filter]
    simp only [Fin.sum_univ_succ, Fin.isValue, cs3Profile,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    norm_num
  have hpr04 : probSuccess cs3Profile 0 4 = ((416 : ℕ) : ℝ) / ((2701 : ℕ) : ℝ) := by
    unfold probSuccess netSupport Profile.weight
    rw [Finset.sum_filter]
    simp only [Fin.sum_univ_succ, Fin.isValue, cs3Profile,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    norm_num
  have hscP : offerScenarioPrinted cs3Profile ((9 : ℕ) : ℝ) ((5 : ℕ) : ℝ) 1 1 1 1 4 0 =
      Scenario.jAcquiesces := by
    unfold offerScenarioPrinted offerScenario playerEU classifyScenario expectedUtility
    rw [hpp40, hpp04]
    simp only [utilSuccess_one, utilFail_one, utilStatusQuo_one,
      cs3Profile, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons]
    norm_num
  have hscR : offerScenarioRefined cs3Profile ((9 : ℕ) : ℝ) ((5 : ℕ) : ℝ) 1 1 1 1 4 0 =
      Scenario.compromise := by
    unfold offerScenarioRefined offerScenario playerEU classifyScenario expectedUtility
    rw [hpr40, hpr04]
    simp only [utilSuccess_one, utilFail_one, utilStatusQuo_one,
      cs3Profile, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons]
    norm_num
  refine ⟨hpr40, hscP, hscR, ?_⟩
  rw [hscP, hscR]; decide

/-! ## 2. Non-Vacuous Empty-Profile Coverage -/

/-- Position-based net support `w_k (|x_k - xj| - |x_k - xi|)` for arbitrary real positions `xi, xj`. -/
def netSupportPos {n : ℕ} (p : Profile n) (xi xj : ℝ) (k : Fin n) : ℝ :=
  p.weight k * (|p.pos k - xj| - |p.pos k - xi|)

/-- Position-based absolute-support denominator `∑_k |a_k|`. -/
noncomputable def absSupportSumPos {n : ℕ} (p : Profile n) (xi xj : ℝ) : ℝ :=
  ∑ k : Fin n, |netSupportPos p xi xj k|

/--
Position-based robust win probability: accepts arbitrary real positions `xi, xj` so it can be
evaluated non-vacuously even on `emptyProfile : Profile 0`, returning `1/2` when the
denominator vanishes.
-/
noncomputable def probSuccessPosRobust {n : ℕ} (p : Profile n) (xi xj : ℝ) : ℝ :=
  if absSupportSumPos p xi xj = 0 then 1 / ((2 : ℕ) : ℝ)
  else (∑ k ∈ Finset.univ.filter (fun k => 0 < netSupportPos p xi xj k),
    netSupportPos p xi xj k) / absSupportSumPos p xi xj

/-- On any profile with players `i, j`, `probSuccessPosRobust` agrees with `probSuccessRobust`. -/
theorem probSuccessPosRobust_eq_probSuccessRobust {n : ℕ} (p : Profile n) (i j : Fin n) :
    probSuccessPosRobust p (p.pos i) (p.pos j) = probSuccessRobust p i j := by
  rfl

/-- Non-vacuous empty-profile evaluation: for every `xi, xj ∈ ℝ`, the robust probability on `emptyProfile` is `1/2`. -/
theorem probSuccessPosRobust_emptyProfile (xi xj : ℝ) :
    probSuccessPosRobust emptyProfile xi xj = 1 / ((2 : ℕ) : ℝ) := by
  unfold probSuccessPosRobust absSupportSumPos
  simp

/-- Non-vacuous empty-profile total weight and median property. -/
theorem emptyProfile_totalWeight_and_median (μ : ℝ) :
    emptyProfile.totalWeight = 0 ∧ IsWeightedMedian emptyProfile μ := by
  refine ⟨by simp [Profile.totalWeight], ?_⟩
  unfold IsWeightedMedian Profile.totalWeight
  simp

/-! ## 3. Divergence Characterization: Aggregate Distance vs Weighted Majority -/

/--
Exact decomposition relating Preana's unnormalized pairwise vote `ṽ(y, z)` to the weighted
majority margin `M(y, z)` for any `y < z` with midpoint `m = (y + z) / 2`:
`ṽ(y, z) = (z - y) M(y, z) - 2 ∑_{y < x_k < m} w_k (x_k - y) + 2 ∑_{m < x_k < z} w_k (z - x_k)`.
-/
theorem unnormPairwiseVote_eq_majority_sub_interior {n : ℕ} (p : Profile n) {y z : ℝ}
    (hyz : y < z) :
    unnormPairwiseVote p y z =
      (z - y) * (majorityWeight p y z - majorityWeight p z y) -
      ((2 : ℕ) : ℝ) *
        (∑ k ∈ Finset.univ.filter (fun k => y < p.pos k ∧ p.pos k < (y + z) / ((2 : ℕ) : ℝ)),
          p.weight k * (p.pos k - y)) +
      ((2 : ℕ) : ℝ) *
        (∑ k ∈ Finset.univ.filter (fun k => (y + z) / ((2 : ℕ) : ℝ) < p.pos k ∧ p.pos k < z),
          p.weight k * (z - p.pos k)) := by
  set m := (y + z) / ((2 : ℕ) : ℝ)
  have hm_eq : m = (y + z) / 2 := by simp only [m]; push_cast; rfl
  have hmaj_l : majorityWeight p y z =
      ∑ k : Fin n, if p.pos k < m then p.weight k else 0 := by
    unfold majorityWeight
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hiff : |p.pos k - y| < |p.pos k - z| ↔ p.pos k < m := by
      have h1 : |p.pos k - y| < |p.pos k - z| ↔ (p.pos k - y) ^ 2 < (p.pos k - z) ^ 2 := by
        rw [← sq_lt_sq]
      rw [h1, hm_eq]
      constructor <;> intro h <;> nlinarith
    by_cases h : p.pos k < m <;> simp [hiff, h]
  have hmaj_r : majorityWeight p z y =
      ∑ k : Fin n, if m < p.pos k then p.weight k else 0 := by
    unfold majorityWeight
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hiff : |p.pos k - z| < |p.pos k - y| ↔ m < p.pos k := by
      have h1 : |p.pos k - z| < |p.pos k - y| ↔ (p.pos k - z) ^ 2 < (p.pos k - y) ^ 2 := by
        rw [← sq_lt_sq]
      rw [h1, hm_eq]
      constructor <;> intro h <;> nlinarith
    by_cases h : m < p.pos k <;> simp [hiff, h]
  rw [hmaj_l, hmaj_r, Finset.sum_filter, Finset.sum_filter]
  unfold unnormPairwiseVote
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hle : p.pos k ≤ y
  · have hltm : p.pos k < m := by rw [hm_eq]; linarith
    have hnotm : ¬ m < p.pos k := not_lt.mpr (le_of_lt hltm)
    have hnoty : ¬ y < p.pos k := not_lt.mpr hle
    have hle_z : p.pos k ≤ z := by linarith
    rw [abs_of_nonpos (sub_nonpos.mpr hle_z), abs_of_nonpos (sub_nonpos.mpr hle)]
    simp [hltm, hnotm, hnoty]
    ring
  · push Not at hle
    by_cases hge : z ≤ p.pos k
    · have hgtm : m < p.pos k := by rw [hm_eq]; linarith
      have hnotm : ¬ p.pos k < m := not_lt.mpr (le_of_lt hgtm)
      have hnotz : ¬ p.pos k < z := not_lt.mpr hge
      rw [abs_of_nonneg (sub_nonneg.mpr hge), abs_of_nonneg (sub_nonneg.mpr (le_of_lt hle))]
      simp [hgtm, hnotm, hnotz]
      ring
    · push Not at hge
      rw [abs_of_neg (sub_neg.mpr hge), abs_of_pos (sub_pos.mpr hle)]
      by_cases hltm : p.pos k < m
      · have hnotm : ¬ m < p.pos k := not_lt.mpr (le_of_lt hltm)
        simp [hltm, hnotm, hle, hge]
        push_cast; ring
      · by_cases hgtm : m < p.pos k
        · simp [hltm, hgtm, hle, hge]
          push_cast; ring
        · have heq : p.pos k = m := le_antisymm (not_lt.mp hgtm) (not_lt.mp hltm)
          simp only [hltm, hgtm, and_false, false_and, ↓reduceIte, mul_zero, sub_zero, add_zero]
          rw [heq, hm_eq]
          ring

/-- When no positive-weight player lies strictly in `(y, z)`, `ṽ(y, z) = (z - y) M(y, z)`. -/
theorem unnormPairwiseVote_eq_of_no_interior {n : ℕ} (p : Profile n) {y z : ℝ}
    (hyz : y < z) (hno : ∀ k : Fin n, y < p.pos k → p.pos k < z → p.weight k = 0) :
    unnormPairwiseVote p y z = (z - y) * (majorityWeight p y z - majorityWeight p z y) := by
  rw [unnormPairwiseVote_eq_majority_sub_interior p hyz]
  have h1 : (∑ k ∈ Finset.univ.filter (fun k => y < p.pos k ∧ p.pos k < (y + z) / ((2 : ℕ) : ℝ)),
      p.weight k * (p.pos k - y)) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hltz : p.pos k < z := by push_cast at hk; linarith
    rw [hno k hk.1 hltz, zero_mul]
  have h2 : (∑ k ∈ Finset.univ.filter (fun k => (y + z) / ((2 : ℕ) : ℝ) < p.pos k ∧ p.pos k < z),
      p.weight k * (z - p.pos k)) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hgty : y < p.pos k := by push_cast at hk; linarith
    rw [hno k hgty hk.2, zero_mul]
  rw [h1, h2]
  ring

/-- With no positive-weight interior voter in `(y, z)`, aggregate distance and weighted majority agree. -/
theorem aggregateDistance_iff_weightedMajority_of_no_interior {n : ℕ} (p : Profile n) {y z : ℝ}
    (hyz : y < z) (hno : ∀ k : Fin n, y < p.pos k → p.pos k < z → p.weight k = 0) :
    0 ≤ unnormPairwiseVote p y z ↔ WeightedMajorityPref p y z := by
  rw [unnormPairwiseVote_eq_of_no_interior p hyz hno]
  unfold WeightedMajorityPref
  have hpos : 0 < z - y := sub_pos.mpr hyz
  constructor
  · intro h
    have hsub : 0 ≤ majorityWeight p y z - majorityWeight p z y :=
      nonneg_of_mul_nonneg_right h hpos
    linarith
  · intro h
    exact mul_nonneg (le_of_lt hpos) (sub_nonneg.mpr h)

/--
Directional interior-voter necessity (left half): if weighted majority weakly prefers `y` to `z`
(`y < z`) while aggregate distance strictly prefers `z` to `y`, then some positive-weight player
lies strictly in `(y, (y + z) / 2)`.
-/
theorem exists_left_interior_voter_of_divergence {n : ℕ} (p : Profile n) {y z : ℝ}
    (hyz : y < z) (hmaj : WeightedMajorityPref p y z) (hdist : unnormPairwiseVote p y z < 0) :
    ∃ k : Fin n, 0 < p.weight k ∧ y < p.pos k ∧ p.pos k < (y + z) / ((2 : ℕ) : ℝ) := by
  by_contra hnone
  have hleft : (∑ k ∈ Finset.univ.filter (fun k => y < p.pos k ∧ p.pos k < (y + z) / ((2 : ℕ) : ℝ)),
      p.weight k * (p.pos k - y)) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hw_le : p.weight k ≤ 0 := by
      by_contra hpos
      push Not at hpos
      exact hnone ⟨k, hpos, hk.1, hk.2⟩
    have hw0 : p.weight k = 0 := le_antisymm hw_le (p.weight_nonneg k)
    rw [hw0, zero_mul]
  have hright : 0 ≤ ∑ k ∈ Finset.univ.filter (fun k => (y + z) / ((2 : ℕ) : ℝ) < p.pos k ∧ p.pos k < z),
      p.weight k * (z - p.pos k) := by
    refine Finset.sum_nonneg fun k hk => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact mul_nonneg (p.weight_nonneg k) (le_of_lt (sub_pos.mpr hk.2))
  have hmaj_nonneg : 0 ≤ (z - y) * (majorityWeight p y z - majorityWeight p z y) :=
    mul_nonneg (le_of_lt (sub_pos.mpr hyz)) (sub_nonneg.mpr hmaj)
  rw [unnormPairwiseVote_eq_majority_sub_interior p hyz, hleft] at hdist
  push_cast at hdist
  linarith

/--
Directional interior-voter necessity (right half): if weighted majority weakly prefers `z` to `y`
(`y < z`) while aggregate distance strictly prefers `y` to `z`, then some positive-weight player
lies strictly in `((y + z) / 2, z)`.
-/
theorem exists_right_interior_voter_of_divergence {n : ℕ} (p : Profile n) {y z : ℝ}
    (hyz : y < z) (hmaj : WeightedMajorityPref p z y) (hdist : 0 < unnormPairwiseVote p y z) :
    ∃ k : Fin n, 0 < p.weight k ∧ (y + z) / ((2 : ℕ) : ℝ) < p.pos k ∧ p.pos k < z := by
  by_contra hnone
  have hright : (∑ k ∈ Finset.univ.filter (fun k => (y + z) / ((2 : ℕ) : ℝ) < p.pos k ∧ p.pos k < z),
      p.weight k * (z - p.pos k)) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hw_le : p.weight k ≤ 0 := by
      by_contra hpos
      push Not at hpos
      exact hnone ⟨k, hpos, hk.1, hk.2⟩
    have hw0 : p.weight k = 0 := le_antisymm hw_le (p.weight_nonneg k)
    rw [hw0, zero_mul]
  have hleft : 0 ≤ ∑ k ∈ Finset.univ.filter (fun k => y < p.pos k ∧ p.pos k < (y + z) / ((2 : ℕ) : ℝ)),
      p.weight k * (p.pos k - y) := by
    refine Finset.sum_nonneg fun k hk => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact mul_nonneg (p.weight_nonneg k) (le_of_lt (sub_pos.mpr hk.1))
  have hmaj_nonpos : (z - y) * (majorityWeight p y z - majorityWeight p z y) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt (sub_pos.mpr hyz)) (sub_nonpos.mpr hmaj)
  rw [unnormPairwiseVote_eq_majority_sub_interior p hyz, hright] at hdist
  push_cast at hdist
  linarith

/-- Any disagreement between aggregate distance and weighted majority on `(y, z)` requires a positive-weight interior voter in `(y, z)`. -/
theorem exists_interior_voter_of_divergence {n : ℕ} (p : Profile n) {y z : ℝ}
    (hyz : y < z) (hdis : ¬ (0 ≤ unnormPairwiseVote p y z ↔ WeightedMajorityPref p y z)) :
    ∃ k : Fin n, 0 < p.weight k ∧ y < p.pos k ∧ p.pos k < z := by
  by_contra hnone
  apply hdis
  refine aggregateDistance_iff_weightedMajority_of_no_interior p hyz fun k hk1 hk2 => ?_
  have hw_le : p.weight k ≤ 0 := by
    by_contra hpos
    push Not at hpos
    exact hnone ⟨k, hpos, hk1, hk2⟩
  exact le_antisymm hw_le (p.weight_nonneg k)

/-- Both rules share every weighted median as a weak Condorcet / majority winner. -/
theorem weightedMedian_shared_winner {n : ℕ} (p : Profile n) {μ : ℝ}
    (hμ : IsWeightedMedian p μ) :
    IsCondorcetWinner p μ ∧ IsWeightedMajorityWinner p μ :=
  ⟨weightedMedian_isCondorcetWinner p hμ, weightedMedian_isWeightedMajorityWinner p hμ⟩

/-- Majority-vote win probability `M(i, j) / (M(i, j) + M(j, i))`, defaulting to `1/2` on a zero denominator. -/
noncomputable def probSuccessMajority {n : ℕ} (p : Profile n) (i j : Fin n) : ℝ :=
  let denom := majorityWeight p (p.pos i) (p.pos j) + majorityWeight p (p.pos j) (p.pos i)
  if denom = 0 then 1 / ((2 : ℕ) : ℝ)
  else majorityWeight p (p.pos i) (p.pos j) / denom

/-- Offer scenario selected when win probabilities come from weighted majority rather than aggregate distance. -/
noncomputable def offerScenarioMajority {n : ℕ} (p : Profile n) (span μ Qi Qj ri rj : ℝ)
    (i j : Fin n) : Scenario :=
  offerScenario p span μ Qi Qj ri rj (probSuccessMajority p i j) (probSuccessMajority p j i) i j

/-- Minimal 3-player profile with one interior voter at `4 ∈ (0, 5)` where the two rules diverge and flip the scenario. -/
noncomputable def divergenceProfile3 : Profile 3 where
  pos := ![0, ((4 : ℕ) : ℝ), ((10 : ℕ) : ℝ)]
  cap := ![((10 : ℕ) : ℝ) / ((7 : ℕ) : ℝ), ((2 : ℕ) : ℝ), ((2 : ℕ) : ℝ)]
  sal := ![((7 : ℕ) : ℝ) / ((10 : ℕ) : ℝ), 1, 1]
  cap_nonneg := by intro i; fin_cases i <;> norm_num
  sal_nonneg := by intro i; fin_cases i <;> norm_num
  sal_le_one := by intro i; fin_cases i <;> norm_num

/--
Tightness and decision impact of rule divergence: in `divergenceProfile3`, a single interior
voter at `4 ∈ (0, 5)` makes weighted majority favor player `0` over player `2` (`3 > 2`) while
aggregate distance favors player `2` (`ṽ(0, 10) = -6 < 0`), flipping Preana's scenario at
`Q = 1, r = 1` from `compromise` (aggregate distance) to `conflict` (weighted majority).
-/
theorem divergenceProfile3_scenario_flip :
    unnormPairwiseVote divergenceProfile3 0 ((10 : ℕ) : ℝ) = -((6 : ℕ) : ℝ) ∧
    majorityWeight divergenceProfile3 0 ((10 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) ∧
    majorityWeight divergenceProfile3 ((10 : ℕ) : ℝ) 0 = ((2 : ℕ) : ℝ) ∧
    offerScenarioRefined divergenceProfile3 ((10 : ℕ) : ℝ) ((4 : ℕ) : ℝ) 1 1 1 1 0 2 =
      Scenario.compromise ∧
    offerScenarioMajority divergenceProfile3 ((10 : ℕ) : ℝ) ((4 : ℕ) : ℝ) 1 1 1 1 0 2 =
      Scenario.conflict ∧
    offerScenarioRefined divergenceProfile3 ((10 : ℕ) : ℝ) ((4 : ℕ) : ℝ) 1 1 1 1 0 2 ≠
      offerScenarioMajority divergenceProfile3 ((10 : ℕ) : ℝ) ((4 : ℕ) : ℝ) 1 1 1 1 0 2 := by
  have hv : unnormPairwiseVote divergenceProfile3 0 ((10 : ℕ) : ℝ) = -((6 : ℕ) : ℝ) := by
    unfold unnormPairwiseVote Profile.weight
    simp only [Fin.sum_univ_three, Fin.isValue, divergenceProfile3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
    norm_num
  have hm02 : majorityWeight divergenceProfile3 0 ((10 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by
    unfold majorityWeight Profile.weight
    rw [Finset.sum_filter]
    simp only [Fin.sum_univ_three, Fin.isValue, divergenceProfile3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
    norm_num
  have hm20 : majorityWeight divergenceProfile3 ((10 : ℕ) : ℝ) 0 = ((2 : ℕ) : ℝ) := by
    unfold majorityWeight Profile.weight
    rw [Finset.sum_filter]
    simp only [Fin.sum_univ_three, Fin.isValue, divergenceProfile3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
    norm_num
  have hpR02 : probSuccess divergenceProfile3 0 2 = ((7 : ℕ) : ℝ) / ((17 : ℕ) : ℝ) := by
    unfold probSuccess netSupport Profile.weight
    rw [Finset.sum_filter]
    simp only [Fin.sum_univ_three, Fin.isValue, divergenceProfile3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
    norm_num
  have hpR20 : probSuccess divergenceProfile3 2 0 = ((10 : ℕ) : ℝ) / ((17 : ℕ) : ℝ) := by
    unfold probSuccess netSupport Profile.weight
    rw [Finset.sum_filter]
    simp only [Fin.sum_univ_three, Fin.isValue, divergenceProfile3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
    norm_num
  have hpM02 : probSuccessMajority divergenceProfile3 0 2 = ((3 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) := by
    unfold probSuccessMajority
    have hpos0 : divergenceProfile3.pos 0 = 0 := by simp [divergenceProfile3]
    have hpos2 : divergenceProfile3.pos 2 = ((10 : ℕ) : ℝ) := by simp [divergenceProfile3]
    rw [hpos0, hpos2, hm02, hm20]; norm_num
  have hpM20 : probSuccessMajority divergenceProfile3 2 0 = ((2 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) := by
    unfold probSuccessMajority
    have hpos0 : divergenceProfile3.pos 0 = 0 := by simp [divergenceProfile3]
    have hpos2 : divergenceProfile3.pos 2 = ((10 : ℕ) : ℝ) := by simp [divergenceProfile3]
    rw [hpos0, hpos2, hm02, hm20]; norm_num
  have hscR : offerScenarioRefined divergenceProfile3 ((10 : ℕ) : ℝ) ((4 : ℕ) : ℝ) 1 1 1 1 0 2 =
      Scenario.compromise := by
    unfold offerScenarioRefined offerScenario playerEU classifyScenario expectedUtility
    rw [hpR02, hpR20]
    simp only [utilSuccess_one, utilFail_one, utilStatusQuo_one,
      divergenceProfile3, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.cons_val_succ, Matrix.head_cons]
    norm_num
  have hscM : offerScenarioMajority divergenceProfile3 ((10 : ℕ) : ℝ) ((4 : ℕ) : ℝ) 1 1 1 1 0 2 =
      Scenario.conflict := by
    unfold offerScenarioMajority offerScenario playerEU classifyScenario expectedUtility
    rw [hpM02, hpM20]
    simp only [utilSuccess_one, utilFail_one, utilStatusQuo_one,
      divergenceProfile3, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.cons_val_succ, Matrix.head_cons]
    norm_num
  refine ⟨hv, hm02, hm20, hscR, hscM, ?_⟩
  rw [hscR, hscM]; decide


/-- Case Study 1 (Table 1, Oil Floor Price, 17 players) as a `Profile 17`. -/
noncomputable def cs1Profile : Profile 17 where
  pos := ![((1425 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), ((1420 : ℕ) : ℝ) / ((100 : ℕ) : ℝ),
           ((1420 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), ((1410 : ℕ) : ℝ) / ((100 : ℕ) : ℝ),
           ((1410 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), ((1410 : ℕ) : ℝ) / ((100 : ℕ) : ℝ),
           ((1400 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), ((1395 : ℕ) : ℝ) / ((100 : ℕ) : ℝ),
           ((1390 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), ((1375 : ℕ) : ℝ) / ((100 : ℕ) : ℝ),
           ((1340 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), ((1335 : ℕ) : ℝ) / ((100 : ℕ) : ℝ),
           ((1325 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), ((1300 : ℕ) : ℝ) / ((100 : ℕ) : ℝ),
           ((1300 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), ((1290 : ℕ) : ℝ) / ((100 : ℕ) : ℝ),
           ((1285 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)]
  cap := ![((65 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), ((85 : ℕ) : ℝ) / ((100 : ℕ) : ℝ),
           ((55 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), ((70 : ℕ) : ℝ) / ((100 : ℕ) : ℝ),
           ((50 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), ((75 : ℕ) : ℝ) / ((100 : ℕ) : ℝ),
           ((65 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), ((85 : ℕ) : ℝ) / ((100 : ℕ) : ℝ),
           ((95 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), ((60 : ℕ) : ℝ) / ((100 : ℕ) : ℝ),
           ((95 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), ((45 : ℕ) : ℝ) / ((100 : ℕ) : ℝ),
           1, ((105 : ℕ) : ℝ) / ((100 : ℕ) : ℝ),
           ((60 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), ((80 : ℕ) : ℝ) / ((100 : ℕ) : ℝ),
           ((75 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)]
  sal := ![((80 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), ((85 : ℕ) : ℝ) / ((100 : ℕ) : ℝ),
           ((65 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), ((75 : ℕ) : ℝ) / ((100 : ℕ) : ℝ),
           ((75 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), ((75 : ℕ) : ℝ) / ((100 : ℕ) : ℝ),
           ((90 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), ((85 : ℕ) : ℝ) / ((100 : ℕ) : ℝ),
           ((90 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), ((80 : ℕ) : ℝ) / ((100 : ℕ) : ℝ),
           ((95 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), ((75 : ℕ) : ℝ) / ((100 : ℕ) : ℝ),
           ((90 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), ((90 : ℕ) : ℝ) / ((100 : ℕ) : ℝ),
           ((70 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), ((85 : ℕ) : ℝ) / ((100 : ℕ) : ℝ),
           ((75 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)]
  cap_nonneg := by intro i; fin_cases i <;> norm_num
  sal_nonneg := by intro i; fin_cases i <;> norm_num
  sal_le_one := by intro i; fin_cases i <;> norm_num

/--
Case Study 1 (Table 1 row 0 = HAWKS [cap 0.65, pos 14.25, sal 0.80] vs row 12 = ABDULLAH
[cap 1.00, pos 13.25, sal 0.90], `Q = 1`, `r = 1`): weighted majority favors HAWKS
(`209/40 = 5.225 > 1899/400 = 4.7475`), whereas Preana's aggregate-distance rule favors ABDULLAH
(`ṽ = -2111/2000 < 0`), changing the offer scenario (under the `e_i + e_j = 0` boundary convention)
from `compromise` (aggregate distance) to `conflict` (weighted majority).
-/
theorem cs1_hawks_abdullah_rule_divergence :
    unnormPairwiseVote cs1Profile (cs1Profile.pos 0) (cs1Profile.pos 12) < 0 ∧
    majorityWeight cs1Profile (cs1Profile.pos 12) (cs1Profile.pos 0) <
      majorityWeight cs1Profile (cs1Profile.pos 0) (cs1Profile.pos 12) ∧
    offerScenarioRefined cs1Profile (((14 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) (((55 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) 1 1 1 1 0 12 =
      Scenario.compromise ∧
    offerScenarioMajority cs1Profile (((14 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) (((55 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) 1 1 1 1 0 12 =
      Scenario.conflict ∧
    offerScenarioRefined cs1Profile (((14 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) (((55 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) 1 1 1 1 0 12 ≠
      offerScenarioMajority cs1Profile (((14 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) (((55 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) 1 1 1 1 0 12 := by
  have hv : unnormPairwiseVote cs1Profile (cs1Profile.pos 0) (cs1Profile.pos 12) =
      -(((2111 : ℕ) : ℝ) / ((2000 : ℕ) : ℝ)) := by
    unfold unnormPairwiseVote Profile.weight
    simp only [Fin.sum_univ_succ, Fin.isValue, cs1Profile,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    norm_num
  have hm0 : majorityWeight cs1Profile (cs1Profile.pos 0) (cs1Profile.pos 12) =
      ((209 : ℕ) : ℝ) / ((40 : ℕ) : ℝ) := by
    unfold majorityWeight Profile.weight
    rw [Finset.sum_filter]
    simp only [Fin.sum_univ_succ, Fin.isValue, cs1Profile,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    norm_num
  have hm12 : majorityWeight cs1Profile (cs1Profile.pos 12) (cs1Profile.pos 0) =
      ((1899 : ℕ) : ℝ) / ((400 : ℕ) : ℝ) := by
    unfold majorityWeight Profile.weight
    rw [Finset.sum_filter]
    simp only [Fin.sum_univ_succ, Fin.isValue, cs1Profile,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    norm_num
  have hpR0 : probSuccess cs1Profile 0 12 = ((13415 : ℕ) : ℝ) / ((31052 : ℕ) : ℝ) := by
    unfold probSuccess netSupport Profile.weight
    rw [Finset.sum_filter]
    simp only [Fin.sum_univ_succ, Fin.isValue, cs1Profile,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    norm_num
  have hpR12 : probSuccess cs1Profile 12 0 = ((17637 : ℕ) : ℝ) / ((31052 : ℕ) : ℝ) := by
    unfold probSuccess netSupport Profile.weight
    rw [Finset.sum_filter]
    simp only [Fin.sum_univ_succ, Fin.isValue, cs1Profile,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    norm_num
  have hpM0 : probSuccessMajority cs1Profile 0 12 = ((2090 : ℕ) : ℝ) / ((3989 : ℕ) : ℝ) := by
    unfold probSuccessMajority
    rw [hm0, hm12]; norm_num
  have hpM12 : probSuccessMajority cs1Profile 12 0 = ((1899 : ℕ) : ℝ) / ((3989 : ℕ) : ℝ) := by
    unfold probSuccessMajority
    rw [hm0, hm12]; norm_num
  have hscR : offerScenarioRefined cs1Profile (((14 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) (((55 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) 1 1 1 1 0 12 =
      Scenario.compromise := by
    unfold offerScenarioRefined offerScenario playerEU classifyScenario expectedUtility
    rw [hpR0, hpR12]
    simp only [utilSuccess_one, utilFail_one, utilStatusQuo_one,
      cs1Profile, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons]
    norm_num
  have hscM : offerScenarioMajority cs1Profile (((14 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) (((55 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) 1 1 1 1 0 12 =
      Scenario.conflict := by
    unfold offerScenarioMajority offerScenario playerEU classifyScenario expectedUtility
    rw [hpM0, hpM12]
    simp only [utilSuccess_one, utilFail_one, utilStatusQuo_one,
      cs1Profile, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons]
    norm_num
  refine ⟨by rw [hv]; norm_num, by rw [hm0, hm12]; norm_num, hscR, hscM, ?_⟩
  rw [hscR, hscM]; decide

/-! ## 4. Reachable Bargaining Trajectories and Decision Impact of Clamping -/

/-- Expected utility at `Q = 1` as a function of the risk factor `r`. -/
noncomputable def endogenousEU (Sj P d r : ℝ) : ℝ :=
  expectedUtility Sj P 1 0 (utilSuccess d r) (utilFail d r) (utilStatusQuo r) 0 0

/--
For `0 < d < 1`, `S_j ∈ [0, 1]`, and `P ∈ (1/2, 1]`, expected utility at `Q = 1` is strictly
positive for every risk factor `r ∈ (0, 1]` (by concavity of `x ↦ x^r`).
-/
theorem endogenousEU_pos_of_r_mem_Ioc {Sj P d r : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1) (hSj0 : 0 ≤ Sj) (hSj1 : Sj ≤ 1)
    (hP : 1 / ((2 : ℕ) : ℝ) < P) (hP1 : P ≤ 1) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    0 < endogenousEU Sj P d r := by
  set a := (1 - d) / ((2 : ℕ) : ℝ)
  set c := (1 + d) / ((2 : ℕ) : ℝ)
  set α := 1 - Sj * (1 - P)
  have ha : 0 < a := by simp only [a]; push_cast; linarith
  have hc : 0 < c := by simp only [c]; push_cast; linarith
  have hac : a < c := by simp only [a, c]; push_cast; linarith
  have hmid : (1 / ((2 : ℕ) : ℝ)) * a + (1 / ((2 : ℕ) : ℝ)) * c = 1 / ((2 : ℕ) : ℝ) := by
    simp only [a, c]; push_cast; ring
  have hα : 1 / ((2 : ℕ) : ℝ) < α := by
    simp only [α]; push_cast at hP ⊢; nlinarith
  have har_lt : a ^ r < c ^ r := Real.rpow_lt_rpow (le_of_lt ha) hac hr0
  have hconc := Real.concaveOn_rpow (le_of_lt hr0) hr1
  have hjensen : (1 / ((2 : ℕ) : ℝ)) * a ^ r + (1 / ((2 : ℕ) : ℝ)) * c ^ r ≤
      (1 / ((2 : ℕ) : ℝ)) ^ r := by
    have h := hconc.2 (Set.mem_Ici.mpr (le_of_lt ha)) (Set.mem_Ici.mpr (le_of_lt hc))
      (by norm_num : (0 : ℝ) ≤ 1 / ((2 : ℕ) : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / ((2 : ℕ) : ℝ))
      (by norm_num : (1 / ((2 : ℕ) : ℝ)) + (1 / ((2 : ℕ) : ℝ)) = 1)
    simpa only [smul_eq_mul, hmid] using h
  have hcomb : α * a ^ r + (1 - α) * c ^ r < (1 / ((2 : ℕ) : ℝ)) ^ r := by
    have hstrict : α * a ^ r + (1 - α) * c ^ r <
        (1 / ((2 : ℕ) : ℝ)) * a ^ r + (1 / ((2 : ℕ) : ℝ)) * c ^ r := by
      nlinarith
    linarith
  have heq : endogenousEU Sj P d r =
      ((4 : ℕ) : ℝ) * ((1 / ((2 : ℕ) : ℝ)) ^ r - (α * a ^ r + (1 - α) * c ^ r)) := by
    unfold endogenousEU expectedUtility utilSuccess utilFail utilStatusQuo utilBase
    simp only [a, c, α]
    push_cast; ring_nf
  rw [heq]
  push_cast
  linarith

/--
Risk-inversion theorem: for `0 < d < 1`, `S_j ∈ [0, 1]`, and `P ∈ (1/2, 1]`, whenever the
risk factor `r` becomes negative (`r < 0`), expected utility at `Q = 1` becomes strictly
negative, reversing the player's challenge decision.
-/
theorem endogenousEU_neg_of_r_neg {Sj P d r : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1) (hSj0 : 0 ≤ Sj) (hSj1 : Sj ≤ 1)
    (hP : 1 / ((2 : ℕ) : ℝ) < P) (hP1 : P ≤ 1) (hr : r < 0) :
    endogenousEU Sj P d r < 0 := by
  set a := (1 - d) / ((2 : ℕ) : ℝ)
  set c := (1 + d) / ((2 : ℕ) : ℝ)
  set α := 1 - Sj * (1 - P)
  have ha : 0 < a := by simp only [a]; push_cast; linarith
  have hc : 0 < c := by simp only [c]; push_cast; linarith
  have hac : a < c := by simp only [a, c]; push_cast; linarith
  have hα : 1 / ((2 : ℕ) : ℝ) < α := by
    simp only [α]; push_cast at hP ⊢; nlinarith
  have hcr_lt : c ^ r < a ^ r := Real.rpow_lt_rpow_of_neg ha hac hr
  have hprod_lt : a * c < (1 / ((2 : ℕ) : ℝ)) * (1 / ((2 : ℕ) : ℝ)) := by
    simp only [a, c]; push_cast; nlinarith
  have hprod_r : ((1 / ((2 : ℕ) : ℝ)) ^ r) ^ 2 < a ^ r * c ^ r := by
    have h1 : ((1 / ((2 : ℕ) : ℝ)) * (1 / ((2 : ℕ) : ℝ))) ^ r < (a * c) ^ r :=
      Real.rpow_lt_rpow_of_neg (mul_pos ha hc) hprod_lt hr
    rw [Real.mul_rpow (le_of_lt ha) (le_of_lt hc),
        Real.mul_rpow (by norm_num) (by norm_num)] at h1
    nlinarith
  have hamgm : (1 / ((2 : ℕ) : ℝ)) ^ r < (a ^ r + c ^ r) / ((2 : ℕ) : ℝ) := by
    have hsq : ((1 / ((2 : ℕ) : ℝ)) ^ r) ^ 2 < ((a ^ r + c ^ r) / ((2 : ℕ) : ℝ)) ^ 2 := by
      have hge : a ^ r * c ^ r ≤ ((a ^ r + c ^ r) / ((2 : ℕ) : ℝ)) ^ 2 := by
        push_cast; nlinarith [sq_nonneg (a ^ r - c ^ r)]
      linarith
    have hpos1 : 0 < (1 / ((2 : ℕ) : ℝ)) ^ r := Real.rpow_pos_of_pos (by norm_num) r
    have hpos2 : 0 < (a ^ r + c ^ r) / ((2 : ℕ) : ℝ) := by
      have : 0 < a ^ r := Real.rpow_pos_of_pos ha r
      have : 0 < c ^ r := Real.rpow_pos_of_pos hc r
      push_cast; linarith
    nlinarith
  have hcomb : (1 / ((2 : ℕ) : ℝ)) ^ r < α * a ^ r + (1 - α) * c ^ r := by
    have hstrict : (a ^ r + c ^ r) / ((2 : ℕ) : ℝ) < α * a ^ r + (1 - α) * c ^ r := by
      push_cast at hα ⊢; nlinarith
    linarith
  have heq : endogenousEU Sj P d r =
      ((4 : ℕ) : ℝ) * ((1 / ((2 : ℕ) : ℝ)) ^ r - (α * a ^ r + (1 - α) * c ^ r)) := by
    unfold endogenousEU expectedUtility utilSuccess utilFail utilStatusQuo utilBase
    simp only [a, c, α]
    push_cast; ring_nf
  rw [heq]
  push_cast
  linarith

/--
Single round of Preana's endogenous bargaining-and-learning dynamics (unclamped Eq. 7):
if `endogenousEU > 0`, player `i` initiates a challenge, records outcome `o`, and updates
`L` and `r`; otherwise player `i` makes no challenge and the risk and learning state `(r, L)` is unchanged.
-/
noncomputable def bargainingStep (Sj P d β Si : ℝ) (o : OfferOutcome) (st : ℝ × ℤ) : ℝ × ℤ :=
  if 0 < endogenousEU Sj P d st.1 then
    let L' := updateLearn st.2 o
    (updateRisk st.1 β Si L', L')
  else st

/-- Same endogenous bargaining round with the risk update clamped to `[1/2, 2]`. -/
noncomputable def bargainingStepClamped (Sj P d β Si : ℝ) (o : OfferOutcome) (st : ℝ × ℤ) : ℝ × ℤ :=
  if 0 < endogenousEU Sj P d st.1 then
    let L' := updateLearn st.2 o
    (updateRiskClamped st.1 β Si L', L')
  else st

/-- Multi-round unclamped endogenous bargaining trajectory from `(r₀, 0)`. -/
noncomputable def bargainingRun (Sj P d β Si r₀ : ℝ) (o : OfferOutcome) (k : ℕ) : ℝ × ℤ :=
  Nat.rec (motive := fun _ => ℝ × ℤ) (r₀, 0) (fun _ st => bargainingStep Sj P d β Si o st) k

/-- Multi-round clamped endogenous bargaining trajectory from `(r₀, 0)`. -/
noncomputable def bargainingRunClamped (Sj P d β Si r₀ : ℝ) (o : OfferOutcome) (k : ℕ) : ℝ × ℤ :=
  Nat.rec (motive := fun _ => ℝ × ℤ) (r₀, 0) (fun _ st => bargainingStepClamped Sj P d β Si o st) k

private theorem bargainingRun_succ (Sj P d β Si r₀ : ℝ) (o : OfferOutcome) (k : ℕ) :
    bargainingRun Sj P d β Si r₀ o (k + 1) =
      bargainingStep Sj P d β Si o (bargainingRun Sj P d β Si r₀ o k) := rfl

private theorem bargainingRunClamped_succ (Sj P d β Si r₀ : ℝ) (o : OfferOutcome) (k : ℕ) :
    bargainingRunClamped Sj P d β Si r₀ o (k + 1) =
      bargainingStepClamped Sj P d β Si o (bargainingRunClamped Sj P d β Si r₀ o k) := rfl


/--
Under any losing outcome (`learnDelta o < 0`), the clamped endogenous trajectory stays in
`[1/2, 1]` and keeps `endogenousEU > 0` at every round `k`.
-/
theorem bargainingRunClamped_stays_pos {Sj P d β Si r₀ : ℝ} {o : OfferOutcome}
    (hd0 : 0 < d) (hd1 : d < 1) (hSj0 : 0 ≤ Sj) (hSj1 : Sj ≤ 1)
    (hP : 1 / ((2 : ℕ) : ℝ) < P) (hP1 : P ≤ 1) (hβ : 0 < β) (hS : 0 < Si)
    (hrlo : 1 / ((2 : ℕ) : ℝ) ≤ r₀) (hrhi : r₀ ≤ 1)
    (ho : learnDelta o < 0) :
    ∀ k : ℕ,
      1 / ((2 : ℕ) : ℝ) ≤ (bargainingRunClamped Sj P d β Si r₀ o k).1 ∧
      (bargainingRunClamped Sj P d β Si r₀ o k).1 ≤ 1 ∧
      (bargainingRunClamped Sj P d β Si r₀ o k).2 ≤ 0 ∧
      0 < endogenousEU Sj P d (bargainingRunClamped Sj P d β Si r₀ o k).1 := by
  intro k
  induction k with
  | zero =>
    refine ⟨hrlo, hrhi, le_refl 0, ?_⟩
    have hr0_pos : 0 < r₀ := by push_cast at hrlo; linarith
    exact endogenousEU_pos_of_r_mem_Ioc hd0 hd1 hSj0 hSj1 hP hP1 hr0_pos hrhi
  | succ k ih =>
    rcases ih with ⟨hlo, hhi, hL, heu⟩
    simp only [bargainingRunClamped_succ, bargainingStepClamped, heu, ↓reduceIte]
    have hL' : updateLearn (bargainingRunClamped Sj P d β Si r₀ o k).2 o ≤ 0 := by
      unfold updateLearn; omega
    have hL'_cast : ((updateLearn (bargainingRunClamped Sj P d β Si r₀ o k).2 o : ℤ) : ℝ) ≤ 0 := by
      exact_mod_cast hL'
    have hupd_le : updateRisk (bargainingRunClamped Sj P d β Si r₀ o k).1 β Si
        (updateLearn (bargainingRunClamped Sj P d β Si r₀ o k).2 o) ≤ 1 := by
      unfold updateRisk
      have hnonpos : β * Si * ((updateLearn (bargainingRunClamped Sj P d β Si r₀ o k).2 o : ℤ) : ℝ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_of_lt hβ) (le_of_lt hS)) hL'_cast
      linarith
    have hcl_lo : 1 / ((2 : ℕ) : ℝ) ≤
        updateRiskClamped (bargainingRunClamped Sj P d β Si r₀ o k).1 β Si
          (updateLearn (bargainingRunClamped Sj P d β Si r₀ o k).2 o) :=
      (updateRiskClamped_mem_Icc _ _ _ _).1
    have hcl_hi : updateRiskClamped (bargainingRunClamped Sj P d β Si r₀ o k).1 β Si
        (updateLearn (bargainingRunClamped Sj P d β Si r₀ o k).2 o) ≤ 1 := by
      unfold updateRiskClamped
      exact max_le (by norm_num) (le_trans (min_le_right _ _) hupd_le)
    have hcl_pos : 0 < updateRiskClamped (bargainingRunClamped Sj P d β Si r₀ o k).1 β Si
        (updateLearn (bargainingRunClamped Sj P d β Si r₀ o k).2 o) := by
      push_cast at hcl_lo; linarith
    exact ⟨hcl_lo, hcl_hi, hL',
      endogenousEU_pos_of_r_mem_Ioc hd0 hd1 hSj0 hSj1 hP hP1 hcl_pos hcl_hi⟩

/--
General reachable-escape theorem: for any `0 < d < 1`, `S_j ∈ [0, 1]`, `P ∈ (1/2, 1]`,
`β > 0`, `S_i > 0`, `r₀ ∈ [1/2, 1]`, and any losing outcome (`learnDelta o < 0`), the
unclamped endogenous trajectory reaches a finite round `k` with `r_k ≤ 0`.
-/
theorem bargainingRun_exists_nonpos {Sj P d β Si r₀ : ℝ} {o : OfferOutcome}
    (hd0 : 0 < d) (hd1 : d < 1) (hSj0 : 0 ≤ Sj) (hSj1 : Sj ≤ 1)
    (hP : 1 / ((2 : ℕ) : ℝ) < P) (hP1 : P ≤ 1) (hβ : 0 < β) (hS : 0 < Si)
    (hrlo : 1 / ((2 : ℕ) : ℝ) ≤ r₀) (hrhi : r₀ ≤ 1)
    (ho : learnDelta o < 0) :
    ∃ k : ℕ, (bargainingRun Sj P d β Si r₀ o k).1 ≤ 0 := by
  by_contra hall
  push Not at hall
  have hform : ∀ k : ℕ,
      (bargainingRun Sj P d β Si r₀ o k).1 ≤ 1 ∧
      (bargainingRun Sj P d β Si r₀ o k).2 = (k : ℤ) * learnDelta o ∧
      (bargainingRun Sj P d β Si r₀ o k).1 =
        r₀ + β * Si * (learnDelta o : ℝ) * ((k : ℝ) * ((k : ℝ) + 1) / ((2 : ℕ) : ℝ)) := by
    intro k
    induction k with
    | zero =>
      simp [bargainingRun, hrhi]
    | succ k ih =>
      rcases ih with ⟨hhi, hL, hr⟩
      have hpos : 0 < (bargainingRun Sj P d β Si r₀ o k).1 := hall k
      have heu : 0 < endogenousEU Sj P d (bargainingRun Sj P d β Si r₀ o k).1 :=
        endogenousEU_pos_of_r_mem_Ioc hd0 hd1 hSj0 hSj1 hP hP1 hpos hhi
      simp only [bargainingRun_succ, bargainingStep, heu, ↓reduceIte]
      have hL' : updateLearn (bargainingRun Sj P d β Si r₀ o k).2 o = ((k + 1 : ℕ) : ℤ) * learnDelta o := by
        unfold updateLearn; rw [hL]; push_cast; ring
      have hdelta_neg : (learnDelta o : ℝ) < 0 := by exact_mod_cast ho
      have hr' : updateRisk (bargainingRun Sj P d β Si r₀ o k).1 β Si
          (updateLearn (bargainingRun Sj P d β Si r₀ o k).2 o) =
          r₀ + β * Si * (learnDelta o : ℝ) * (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ)) := by
        unfold updateRisk; rw [hr, hL']; push_cast; ring
      have hhi' : updateRisk (bargainingRun Sj P d β Si r₀ o k).1 β Si
          (updateLearn (bargainingRun Sj P d β Si r₀ o k).2 o) ≤ 1 := by
        rw [hr']
        have hnonpos : β * Si * (learnDelta o : ℝ) *
            (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ)) ≤ 0 := by
          have h1 : β * Si * (learnDelta o : ℝ) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_of_lt hβ) (le_of_lt hS)) (le_of_lt hdelta_neg)
          have h2 : 0 ≤ (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ)) := by
            positivity
          exact mul_nonpos_of_nonpos_of_nonneg h1 h2
        linarith
      exact ⟨hhi', hL', hr'⟩
  have hdelta_le : (learnDelta o : ℝ) ≤ -1 := by
    have : learnDelta o ≤ -1 := by omega
    exact_mod_cast this
  obtain ⟨k, hk⟩ := exists_nat_gt (r₀ / (β * Si))
  have hr0_pos : 0 < r₀ := by push_cast at hrlo; linarith
  have hk_pos : 0 < (k : ℝ) := lt_trans (div_pos hr0_pos (mul_pos hβ hS)) hk
  have hterm : r₀ < β * Si * (k : ℝ) := by
    have h1 : r₀ < (k : ℝ) * (β * Si) := (div_lt_iff₀ (mul_pos hβ hS)).mp hk
    linarith
  have hquad : (k : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) / ((2 : ℕ) : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
      have : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0] at hk_pos; simp at hk_pos
      exact_mod_cast this
    push_cast; nlinarith
  have hstep1 : β * Si * (learnDelta o : ℝ) * ((k : ℝ) * ((k : ℝ) + 1) / ((2 : ℕ) : ℝ)) ≤
      -(β * Si * (k : ℝ)) := by
    have h1 : β * Si * (learnDelta o : ℝ) ≤ -(β * Si) := by
      nlinarith [mul_pos hβ hS]
    nlinarith [mul_pos hβ hS]
  have hpos_k := hall k
  rw [(hform k).2.2] at hpos_k
  linarith

/--
Concrete Case Study 3 reachable trajectory (Ghalibaf vs Jalili: `β = 0.01`, `S_i = 1`,
`S_j = 7/10`, `P = 2285/2701`, `d = 4/9`, `r₀ = 1`, `confrontationILoses`):
- At round 6, the unclamped trajectory escapes `[1/2, 2]` with `r_6 = 37/100 < 1/2`.
- At round 8, it crosses below zero with `r_8 = -8/100 < 0`, whereas the clamped trajectory
  remains at `1/2`.
- Consequently, at reachable round 8, clamping changes the selected offer scenario for every
  opponent utility `e_j`.
-/
theorem cs3_ghalibaf_jalili_reachable_escape_and_flip (ej : ℝ) :
    let Sj := ((7 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)
    let P := ((2285 : ℕ) : ℝ) / ((2701 : ℕ) : ℝ)
    let d := ((4 : ℕ) : ℝ) / ((9 : ℕ) : ℝ)
    let β := 1 / ((100 : ℕ) : ℝ)
    let Si := (1 : ℝ)
    (bargainingRun Sj P d β Si 1 OfferOutcome.confrontationILoses 6).1 = ((37 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) ∧
    (bargainingRun Sj P d β Si 1 OfferOutcome.confrontationILoses 8).1 = -(((8 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ∧
    (bargainingRunClamped Sj P d β Si 1 OfferOutcome.confrontationILoses 8).1 = 1 / ((2 : ℕ) : ℝ) ∧
    classifyScenario (endogenousEU Sj P d (bargainingRun Sj P d β Si 1 OfferOutcome.confrontationILoses 8).1) ej ≠
      classifyScenario (endogenousEU Sj P d (bargainingRunClamped Sj P d β Si 1 OfferOutcome.confrontationILoses 8).1) ej := by
  intro Sj P d β Si
  have hd0 : 0 < d := by simp only [d]; norm_num
  have hd1 : d < 1 := by simp only [d]; norm_num
  have hSj0 : 0 ≤ Sj := by simp only [Sj]; norm_num
  have hSj1 : Sj ≤ 1 := by simp only [Sj]; norm_num
  have hP : 1 / ((2 : ℕ) : ℝ) < P := by simp only [P]; norm_num
  have hP1 : P ≤ 1 := by simp only [P]; norm_num
  have hpos_step : ∀ {r : ℝ}, 0 < r → r ≤ 1 → 0 < endogenousEU Sj P d r :=
    fun hr0 hr1 => endogenousEU_pos_of_r_mem_Ioc hd0 hd1 hSj0 hSj1 hP hP1 hr0 hr1
  have hrun_step : ∀ {k : ℕ} {r : ℝ} {L : ℤ},
      bargainingRun Sj P d β Si 1 OfferOutcome.confrontationILoses k = (r, L) →
      0 < r → r ≤ 1 →
      bargainingRun Sj P d β Si 1 OfferOutcome.confrontationILoses (k + 1) =
        (updateRisk r β Si (updateLearn L OfferOutcome.confrontationILoses),
         updateLearn L OfferOutcome.confrontationILoses) := by
    intro k r L hk hr0 hr1
    simp only [bargainingRun_succ, bargainingStep, hk, hpos_step hr0 hr1, ↓reduceIte]
  have hcl_step : ∀ {k : ℕ} {r : ℝ} {L : ℤ},
      bargainingRunClamped Sj P d β Si 1 OfferOutcome.confrontationILoses k = (r, L) →
      0 < r → r ≤ 1 →
      bargainingRunClamped Sj P d β Si 1 OfferOutcome.confrontationILoses (k + 1) =
        (updateRiskClamped r β Si (updateLearn L OfferOutcome.confrontationILoses),
         updateLearn L OfferOutcome.confrontationILoses) := by
    intro k r L hk hr0 hr1
    simp only [bargainingRunClamped_succ, bargainingStepClamped, hk, hpos_step hr0 hr1, ↓reduceIte]
  have hr0 : bargainingRun Sj P d β Si 1 OfferOutcome.confrontationILoses 0 = (1, 0) := rfl
  have hr1 : bargainingRun Sj P d β Si 1 OfferOutcome.confrontationILoses 1 = (((97 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), -3) := by
    rw [hrun_step hr0 (by norm_num) (by norm_num)]; simp only [updateLearn, learnDelta, updateRisk, β, Si]; ext <;> norm_num
  have hr2 : bargainingRun Sj P d β Si 1 OfferOutcome.confrontationILoses 2 = (((91 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), -6) := by
    rw [hrun_step hr1 (by norm_num) (by norm_num)]; simp only [updateLearn, learnDelta, updateRisk, β, Si]; ext <;> norm_num
  have hr3 : bargainingRun Sj P d β Si 1 OfferOutcome.confrontationILoses 3 = (((82 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), -9) := by
    rw [hrun_step hr2 (by norm_num) (by norm_num)]; simp only [updateLearn, learnDelta, updateRisk, β, Si]; ext <;> norm_num
  have hr4 : bargainingRun Sj P d β Si 1 OfferOutcome.confrontationILoses 4 = (((70 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), -12) := by
    rw [hrun_step hr3 (by norm_num) (by norm_num)]; simp only [updateLearn, learnDelta, updateRisk, β, Si]; ext <;> norm_num
  have hr5 : bargainingRun Sj P d β Si 1 OfferOutcome.confrontationILoses 5 = (((55 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), -15) := by
    rw [hrun_step hr4 (by norm_num) (by norm_num)]; simp only [updateLearn, learnDelta, updateRisk, β, Si]; ext <;> norm_num
  have hr6 : bargainingRun Sj P d β Si 1 OfferOutcome.confrontationILoses 6 = (((37 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), -18) := by
    rw [hrun_step hr5 (by norm_num) (by norm_num)]; simp only [updateLearn, learnDelta, updateRisk, β, Si]; ext <;> norm_num
  have hr7 : bargainingRun Sj P d β Si 1 OfferOutcome.confrontationILoses 7 = (((16 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), -21) := by
    rw [hrun_step hr6 (by norm_num) (by norm_num)]; simp only [updateLearn, learnDelta, updateRisk, β, Si]; ext <;> norm_num
  have hr8 : bargainingRun Sj P d β Si 1 OfferOutcome.confrontationILoses 8 = (-(((8 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)), -24) := by
    rw [hrun_step hr7 (by norm_num) (by norm_num)]; simp only [updateLearn, learnDelta, updateRisk, β, Si]; ext <;> norm_num
  have hc0 : bargainingRunClamped Sj P d β Si 1 OfferOutcome.confrontationILoses 0 = (1, 0) := rfl
  have hc1 : bargainingRunClamped Sj P d β Si 1 OfferOutcome.confrontationILoses 1 = (((97 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), -3) := by
    rw [hcl_step hc0 (by norm_num) (by norm_num)]; simp only [updateLearn, learnDelta, updateRiskClamped, updateRisk, β, Si]; ext <;> norm_num
  have hc2 : bargainingRunClamped Sj P d β Si 1 OfferOutcome.confrontationILoses 2 = (((91 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), -6) := by
    rw [hcl_step hc1 (by norm_num) (by norm_num)]; simp only [updateLearn, learnDelta, updateRiskClamped, updateRisk, β, Si]; ext <;> norm_num
  have hc3 : bargainingRunClamped Sj P d β Si 1 OfferOutcome.confrontationILoses 3 = (((82 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), -9) := by
    rw [hcl_step hc2 (by norm_num) (by norm_num)]; simp only [updateLearn, learnDelta, updateRiskClamped, updateRisk, β, Si]; ext <;> norm_num
  have hc4 : bargainingRunClamped Sj P d β Si 1 OfferOutcome.confrontationILoses 4 = (((70 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), -12) := by
    rw [hcl_step hc3 (by norm_num) (by norm_num)]; simp only [updateLearn, learnDelta, updateRiskClamped, updateRisk, β, Si]; ext <;> norm_num
  have hc5 : bargainingRunClamped Sj P d β Si 1 OfferOutcome.confrontationILoses 5 = (((55 : ℕ) : ℝ) / ((100 : ℕ) : ℝ), -15) := by
    rw [hcl_step hc4 (by norm_num) (by norm_num)]; simp only [updateLearn, learnDelta, updateRiskClamped, updateRisk, β, Si]; ext <;> norm_num
  have hc6 : bargainingRunClamped Sj P d β Si 1 OfferOutcome.confrontationILoses 6 = (1 / ((2 : ℕ) : ℝ), -18) := by
    rw [hcl_step hc5 (by norm_num) (by norm_num)]; simp only [updateLearn, learnDelta, updateRiskClamped, updateRisk, β, Si]; ext <;> norm_num
  have hc7 : bargainingRunClamped Sj P d β Si 1 OfferOutcome.confrontationILoses 7 = (1 / ((2 : ℕ) : ℝ), -21) := by
    rw [hcl_step hc6 (by norm_num) (by norm_num)]; simp only [updateLearn, learnDelta, updateRiskClamped, updateRisk, β, Si]; ext <;> norm_num
  have hc8 : bargainingRunClamped Sj P d β Si 1 OfferOutcome.confrontationILoses 8 = (1 / ((2 : ℕ) : ℝ), -24) := by
    rw [hcl_step hc7 (by norm_num) (by norm_num)]; simp only [updateLearn, learnDelta, updateRiskClamped, updateRisk, β, Si]; ext <;> norm_num
  have heu_neg : endogenousEU Sj P d (bargainingRun Sj P d β Si 1 OfferOutcome.confrontationILoses 8).1 < 0 := by
    rw [hr8]
    exact endogenousEU_neg_of_r_neg hd0 hd1 hSj0 hSj1 hP hP1 (by norm_num)
  have heu_pos : 0 < endogenousEU Sj P d (bargainingRunClamped Sj P d β Si 1 OfferOutcome.confrontationILoses 8).1 := by
    rw [hc8]
    exact hpos_step (by norm_num) (by norm_num)
  refine ⟨by rw [hr6], by rw [hr8], by rw [hc8], ?_⟩
  exact classifyScenario_ne_of_sign_flip (Or.inr ⟨le_of_lt heu_neg, heu_pos⟩)

end Bargaining
