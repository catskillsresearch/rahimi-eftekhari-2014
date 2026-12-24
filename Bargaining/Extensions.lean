module

public import Bargaining.Probabilities
public import Bargaining.RiskLearning
public import Bargaining.ExpectedUtility

@[expose] public section

open scoped BigOperators Classical

namespace Bargaining

/-!
# Extensions beyond the paper: robust guarded variants and stronger results

New declarations added after the Palomar review. Nothing in the earlier modules is changed.
Items X1-X5 of the paraphrase in the file source_paraphrase.md.
-/

/-! ## X1. Robust success probability (guard for a zero denominator) -/

/-- Sum of absolute net supports, the denominator of the refined success probability. -/
noncomputable def absSupportSum {n : ℕ} (p : Profile n) (i j : Fin n) : ℝ :=
  ∑ k : Fin n, |netSupport p i j k|

theorem absSupportSum_nonneg {n : ℕ} (p : Profile n) (i j : Fin n) :
    0 ≤ absSupportSum p i j :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem absSupportSum_symm {n : ℕ} (p : Profile n) (i j : Fin n) :
    absSupportSum p j i = absSupportSum p i j := by
  unfold absSupportSum
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [netSupport_antisymm p j i k, abs_neg]

/--
X1: Robust success probability. Equal to the refined probability when the denominator
is positive; returns 1/2 to each side when the denominator is zero.
-/
noncomputable def probSuccessRobust {n : ℕ} (p : Profile n) (i j : Fin n) : ℝ :=
  if absSupportSum p i j = 0 then 1 / ((2 : ℕ) : ℝ) else probSuccess p i j

/-- X1 (a): the robust probability agrees with the refined probability when the denominator is positive. -/
theorem probSuccessRobust_eq_probSuccess {n : ℕ} (p : Profile n) (i j : Fin n)
    (h : 0 < absSupportSum p i j) :
    probSuccessRobust p i j = probSuccess p i j := by
  unfold probSuccessRobust
  rw [ite_eq_right (ne_of_gt h)]

/-- X1: when the denominator is zero, the robust probability is 1/2. -/
theorem probSuccessRobust_zero_denom {n : ℕ} (p : Profile n) (i j : Fin n)
    (h : absSupportSum p i j = 0) :
    probSuccessRobust p i j = 1 / ((2 : ℕ) : ℝ) := by
  unfold probSuccessRobust
  rw [ite_eq_left h]

/-- X1 (b): the robust probability lies in [0, 1] unconditionally. -/
theorem probSuccessRobust_mem_Icc {n : ℕ} (p : Profile n) (i j : Fin n) :
    0 ≤ probSuccessRobust p i j ∧ probSuccessRobust p i j ≤ 1 := by
  unfold probSuccessRobust
  split_ifs
  · norm_num
  · exact probSuccess_mem_Icc p i j

/-- X1 (b): complementarity holds unconditionally for the robust probability. -/
theorem probSuccessRobust_add_symm {n : ℕ} (p : Profile n) (i j : Fin n) :
    probSuccessRobust p i j + probSuccessRobust p j i = 1 := by
  unfold probSuccessRobust
  rw [absSupportSum_symm p i j]
  split_ifs with h
  · norm_num
  · have hpos : 0 < ∑ k : Fin n, |netSupport p i j k| :=
      lt_of_le_of_ne (absSupportSum_nonneg p i j) (Ne.symm h)
    exact probSuccess_add_symm p i j hpos

/-- X1: zero denominator for distinct players with the same position. -/
theorem absSupportSum_eq_zero_of_pos_eq {n : ℕ} (p : Profile n) (i j : Fin n)
    (h : p.pos i = p.pos j) : absSupportSum p i j = 0 := by
  unfold absSupportSum netSupport
  rw [h]
  simp

/-- X1: zero denominator when all voting weights are zero. -/
theorem absSupportSum_eq_zero_of_weights_zero {n : ℕ} (p : Profile n) (i j : Fin n)
    (h : ∀ k, p.weight k = 0) : absSupportSum p i j = 0 := by
  unfold absSupportSum netSupport
  simp [h]

/-! ## X4. Zero span: robust normalized votes and total support -/

/--
X4: Robust pairwise vote. Uses the unnormalized vote divided by the span when the span is
positive, and the unnormalized vote itself otherwise (fallback: no normalization).
-/
noncomputable def pairwiseVoteRobust {n : ℕ} (p : Profile n) (span : ℝ) (j m : Fin n) : ℝ :=
  if 0 < span then unnormPairwiseVote p (p.pos j) (p.pos m) / span
  else unnormPairwiseVote p (p.pos j) (p.pos m)

/-- X4: Robust total support, the sum of robust pairwise votes. -/
noncomputable def totalSupportRobust {n : ℕ} (p : Profile n) (span : ℝ) (j : Fin n) : ℝ :=
  ∑ m : Fin n, pairwiseVoteRobust p span j m

/-- X4 (a): the robust vote agrees with the normalized vote when the span is positive. -/
theorem pairwiseVoteRobust_eq_pairwiseVote {n : ℕ} (p : Profile n) {span : ℝ}
    (h : 0 < span) (j m : Fin n) :
    pairwiseVoteRobust p span j m = pairwiseVote p span j m := by
  unfold pairwiseVoteRobust pairwiseVote
  rw [ite_eq_left h]

/-- X4: at a nonpositive span the robust vote is the unnormalized vote. -/
theorem pairwiseVoteRobust_of_nonpos {n : ℕ} (p : Profile n) {span : ℝ}
    (h : ¬ 0 < span) (j m : Fin n) :
    pairwiseVoteRobust p span j m = unnormPairwiseVote p (p.pos j) (p.pos m) := by
  unfold pairwiseVoteRobust
  rw [ite_eq_right h]

/-- X4: at span zero the original normalized vote is zero (Lean's totalized division). -/
theorem pairwiseVote_span_zero {n : ℕ} (p : Profile n) (j m : Fin n) :
    pairwiseVote p 0 j m = 0 := by
  unfold pairwiseVote
  rw [div_zero]

/-- X4: at span zero the original total support is zero. -/
theorem totalSupport_span_zero {n : ℕ} (p : Profile n) (j : Fin n) :
    totalSupport p 0 j = 0 := by
  unfold totalSupport
  simp [pairwiseVote_span_zero]

/-- X4 (b): antisymmetry of the robust vote for every span. -/
theorem pairwiseVoteRobust_antisymm {n : ℕ} (p : Profile n) (span : ℝ) (j m : Fin n) :
    pairwiseVoteRobust p span j m = -pairwiseVoteRobust p span m j := by
  unfold pairwiseVoteRobust
  split_ifs
  · rw [unnormPairwiseVote_antisymm, neg_div]
  · exact unnormPairwiseVote_antisymm p _ _

/-- X4 (b): the robust self-vote is zero for every span. -/
theorem pairwiseVoteRobust_self {n : ℕ} (p : Profile n) (span : ℝ) (j : Fin n) :
    pairwiseVoteRobust p span j j = 0 := by
  unfold pairwiseVoteRobust unnormPairwiseVote
  split_ifs <;> simp

theorem totalSupportRobust_eq {n : ℕ} (p : Profile n) (span : ℝ) (j : Fin n) :
    totalSupportRobust p span j =
      if 0 < span then
        ((∑ m : Fin n, weightedL1 p (p.pos m)) - (n : ℝ) * weightedL1 p (p.pos j)) / span
      else
        (∑ m : Fin n, weightedL1 p (p.pos m)) - (n : ℝ) * weightedL1 p (p.pos j) := by
  have hsum : ∑ m : Fin n, unnormPairwiseVote p (p.pos j) (p.pos m) =
      (∑ m : Fin n, weightedL1 p (p.pos m)) - (n : ℝ) * weightedL1 p (p.pos j) := by
    simp_rw [unnormPairwiseVote_eq_sub_weightedL1]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  unfold totalSupportRobust pairwiseVoteRobust
  split_ifs
  · rw [← Finset.sum_div, hsum]
  · exact hsum

/--
X4 (b), stronger: for every span, with n ≥ 1, robust total support orders players exactly
as the reverse of weighted L¹ distance.
-/
theorem totalSupportRobust_le_iff_weightedL1_ge {n : ℕ} (hn : 0 < n) (p : Profile n)
    (span : ℝ) (j₁ j₂ : Fin n) :
    totalSupportRobust p span j₁ ≤ totalSupportRobust p span j₂ ↔
      weightedL1 p (p.pos j₂) ≤ weightedL1 p (p.pos j₁) := by
  rw [totalSupportRobust_eq, totalSupportRobust_eq]
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  split_ifs with h
  · rw [div_le_div_iff_of_pos_right h]
    constructor <;> intro hh <;> nlinarith
  · constructor <;> intro hh <;> nlinarith

/-- X4 (b), stronger: a player at a weighted median maximizes robust total support for every span. -/
theorem weightedMedian_maximizes_totalSupportRobust {n : ℕ} (hn : 0 < n) (p : Profile n)
    (span : ℝ) {j : Fin n} (hj : IsWeightedMedian p (p.pos j)) (m : Fin n) :
    totalSupportRobust p span m ≤ totalSupportRobust p span j := by
  rw [totalSupportRobust_le_iff_weightedL1_ge hn p span]
  exact weightedMedian_minimizes_L1 p hj (p.pos m)

/-! ## X3. Weighted-majority Black theorem -/

/-- Total weight of voters strictly closer to y than to z. -/
noncomputable def majorityWeight {n : ℕ} (p : Profile n) (y z : ℝ) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k => |p.pos k - y| < |p.pos k - z|), p.weight k

/--
X3: Weighted-majority preference: the voters strictly closer to μ outweigh the voters
strictly closer to y.
-/
def WeightedMajorityPref {n : ℕ} (p : Profile n) (μ y : ℝ) : Prop :=
  majorityWeight p y μ ≤ majorityWeight p μ y

/-- X3: Weighted-majority Condorcet winner: weakly preferred by weighted majority to every alternative. -/
def IsWeightedMajorityWinner {n : ℕ} (p : Profile n) (μ : ℝ) : Prop :=
  ∀ y : ℝ, WeightedMajorityPref p μ y

theorem sum_left_add_sum_right {n : ℕ} (p : Profile n) (μ : ℝ) :
    (∑ k ∈ Finset.univ.filter (fun k => p.pos k ≤ μ), p.weight k) +
    (∑ k ∈ Finset.univ.filter (fun k => μ < p.pos k), p.weight k) = p.totalWeight := by
  have h := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k : Fin n => p.pos k ≤ μ) p.weight
  have hset : Finset.univ.filter (fun k : Fin n => ¬ p.pos k ≤ μ) =
      Finset.univ.filter (fun k : Fin n => μ < p.pos k) := by
    ext k; simp [not_le]
  rw [hset] at h
  exact h

theorem sum_ge_add_sum_lt {n : ℕ} (p : Profile n) (μ : ℝ) :
    (∑ k ∈ Finset.univ.filter (fun k => μ ≤ p.pos k), p.weight k) +
    (∑ k ∈ Finset.univ.filter (fun k => p.pos k < μ), p.weight k) = p.totalWeight := by
  have h := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k : Fin n => μ ≤ p.pos k) p.weight
  have hset : Finset.univ.filter (fun k : Fin n => ¬ μ ≤ p.pos k) =
      Finset.univ.filter (fun k : Fin n => p.pos k < μ) := by
    ext k; simp [not_le]
  rw [hset] at h
  exact h

/-- X3: Black's median voter theorem for weighted majority: a weighted median is a weighted-majority Condorcet winner. -/
theorem weightedMedian_isWeightedMajorityWinner {n : ℕ} (p : Profile n) {μ : ℝ}
    (hμ : IsWeightedMedian p μ) : IsWeightedMajorityWinner p μ := by
  intro y
  unfold WeightedMajorityPref
  rcases lt_trichotomy y μ with hlt | rfl | hgt
  · -- y < μ: voters preferring y are strictly left of μ; voters ≤ μ prefer μ
    have h1 : majorityWeight p y μ ≤
        ∑ k ∈ Finset.univ.filter (fun k => p.pos k < μ), p.weight k := by
      unfold majorityWeight
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        by_contra hcon
        push Not at hcon
        have : |p.pos k - μ| ≤ |p.pos k - y| := by
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          linarith
        linarith
      · intro k _ _; exact p.weight_nonneg k
    have h2 : (∑ k ∈ Finset.univ.filter (fun k => μ ≤ p.pos k), p.weight k) ≤
        majorityWeight p μ y := by
      unfold majorityWeight
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · intro k _ _; exact p.weight_nonneg k
    have hs := sum_ge_add_sum_lt p μ
    have hm := hμ.2
    have hhalf : p.totalWeight / ((2 : ℕ) : ℝ) = p.totalWeight / 2 := by norm_num
    rw [hhalf] at hm
    linarith
  · simp [majorityWeight]
  · -- μ < y
    have h1 : majorityWeight p y μ ≤
        ∑ k ∈ Finset.univ.filter (fun k => μ < p.pos k), p.weight k := by
      unfold majorityWeight
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        by_contra hcon
        push Not at hcon
        have : |p.pos k - μ| ≤ |p.pos k - y| := by
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          linarith
        linarith
      · intro k _ _; exact p.weight_nonneg k
    have h2 : (∑ k ∈ Finset.univ.filter (fun k => p.pos k ≤ μ), p.weight k) ≤
        majorityWeight p μ y := by
      unfold majorityWeight
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · intro k _ _; exact p.weight_nonneg k
    have hs := sum_left_add_sum_right p μ
    have hm := hμ.1
    have hhalf : p.totalWeight / ((2 : ℕ) : ℝ) = p.totalWeight / 2 := by norm_num
    rw [hhalf] at hm
    linarith

/-- The two-voter profile of the review example: weight 2 at position 4, weight 1 at position 10. -/
noncomputable def exampleProfile : Profile 2 where
  pos := ![4, 10]
  cap := ![2, 1]
  sal := ![1, 1]
  cap_nonneg := by intro k; fin_cases k <;> norm_num
  sal_nonneg := by intro k; fin_cases k <;> norm_num
  sal_le_one := by intro k; fin_cases k <;> norm_num

/--
X3: The aggregate-distance rule and weighted majority differ. For positions 0 and 10,
weighted majority prefers 0 (weights 2 vs 1), while the aggregate-distance score of 0 over 10 is -6.
-/
theorem aggregateDistance_ne_weightedMajority_example :
    majorityWeight exampleProfile 0 10 = 2 ∧
    majorityWeight exampleProfile 10 0 = 1 ∧
    WeightedMajorityPref exampleProfile 0 10 ∧
    unnormPairwiseVote exampleProfile 0 10 = -6 ∧
    ¬ IsCondorcetWinner exampleProfile 0 := by
  have hw0 : exampleProfile.weight 0 = 2 := by
    show exampleProfile.cap 0 * exampleProfile.sal 0 = 2
    norm_num [exampleProfile]
  have hw1 : exampleProfile.weight 1 = 1 := by
    show exampleProfile.cap 1 * exampleProfile.sal 1 = 1
    norm_num [exampleProfile]
  have hp0 : exampleProfile.pos 0 = 4 := rfl
  have hp1 : exampleProfile.pos 1 = 10 := rfl
  have hm1 : majorityWeight exampleProfile 0 10 = 2 := by
    unfold majorityWeight
    have hf : Finset.univ.filter (fun k : Fin 2 =>
        |exampleProfile.pos k - 0| < |exampleProfile.pos k - 10|) = {0} := by
      ext k; fin_cases k <;> simp [hp0, hp1] <;> norm_num
    rw [hf, Finset.sum_singleton, hw0]
  have hm2 : majorityWeight exampleProfile 10 0 = 1 := by
    unfold majorityWeight
    have hf : Finset.univ.filter (fun k : Fin 2 =>
        |exampleProfile.pos k - 10| < |exampleProfile.pos k - 0|) = {1} := by
      ext k; fin_cases k <;> simp [hp0, hp1] <;> norm_num
    rw [hf, Finset.sum_singleton, hw1]
  have hv : unnormPairwiseVote exampleProfile 0 10 = -6 := by
    unfold unnormPairwiseVote
    rw [Fin.sum_univ_two, hw0, hw1, hp0, hp1]
    norm_num
  refine ⟨hm1, hm2, ?_, hv, ?_⟩
  · unfold WeightedMajorityPref; rw [hm1, hm2]; norm_num
  · intro h
    have := h 10
    rw [hv] at this
    norm_num at this

/-! ## X2. Finite-round escape of the repeated-outcome trajectory, and a clamped update -/

theorem learnAfter_succ (o : OfferOutcome) (k : ℕ) :
    learnAfter o (k + 1) = learnAfter o k + learnDelta o := by
  unfold learnAfter; push_cast; ring

/-- X2: the trajectory agrees with the existing iterated update. -/
theorem riskTrajectory_eq_iterateRisk (r β Si : ℝ) (o : OfferOutcome) (k : ℕ) :
    riskTrajectory r β Si o k = (iterateRisk r β Si o k).1 := by
  have hL : ∀ k, (iterateRisk r β Si o k).2 = learnAfter o k := by
    intro k
    induction k with
    | zero => simp [iterateRisk, learnAfter]
    | succ k ih =>
      simp only [iterateRisk, updateLearn]
      rw [ih, learnAfter_succ]
  induction k with
  | zero => simp [riskTrajectory, iterateRisk]
  | succ k ih =>
    simp only [riskTrajectory, iterateRisk]
    rw [ih, hL k]
    congr 1
    simp [learnAfter, updateLearn]
    ring

/-- X2: closed form of the trajectory: r_k = r + β S_i Δ k (k + 1) / 2. -/
theorem riskTrajectory_closed_form (r β Si : ℝ) (o : OfferOutcome) (k : ℕ) :
    riskTrajectory r β Si o k =
      r + β * Si * (learnDelta o : ℝ) * ((k : ℝ) * ((k : ℝ) + 1) / ((2 : ℕ) : ℝ)) := by
  induction k with
  | zero => simp [riskTrajectory]
  | succ k ih =>
    simp only [riskTrajectory, ih, updateRisk, learnAfter]
    push_cast
    ring

/-- X2: repeated losses (Δ = -3) drive the trajectory below every bound, including -1. -/
theorem riskTrajectory_loss_lt {r β Si : ℝ} (hβ : 0 < β) (hS : 0 < Si)
    (o : OfferOutcome) (ho : learnDelta o = -3) (B : ℝ) :
    ∃ k : ℕ, riskTrajectory r β Si o k < B := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 ((r - B) / (β * Si)))
  refine ⟨k, ?_⟩
  rw [riskTrajectory_closed_form, ho]
  have hc : 0 < β * Si := mul_pos hβ hS
  have hk1 : (1 : ℝ) < k := lt_of_le_of_lt (le_max_left _ _) hk
  have hk2 : (r - B) / (β * Si) < k := lt_of_le_of_lt (le_max_right _ _) hk
  have hk3 : r - B < k * (β * Si) := (div_lt_iff₀ hc).mp hk2
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  push_cast
  nlinarith [mul_pos hc (by linarith : (0 : ℝ) < k)]

/-- X2: repeated wins (Δ = +3) drive the trajectory above every bound, including 1 and 2. -/
theorem riskTrajectory_win_gt {r β Si : ℝ} (hβ : 0 < β) (hS : 0 < Si)
    (o : OfferOutcome) (ho : learnDelta o = 3) (B : ℝ) :
    ∃ k : ℕ, B < riskTrajectory r β Si o k := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 ((B - r) / (β * Si)))
  refine ⟨k, ?_⟩
  rw [riskTrajectory_closed_form, ho]
  have hc : 0 < β * Si := mul_pos hβ hS
  have hk1 : (1 : ℝ) < k := lt_of_le_of_lt (le_max_left _ _) hk
  have hk2 : (B - r) / (β * Si) < k := lt_of_le_of_lt (le_max_right _ _) hk
  have hk3 : B - r < k * (β * Si) := (div_lt_iff₀ hc).mp hk2
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  push_cast
  nlinarith [mul_pos hc (by linarith : (0 : ℝ) < k)]

/-- X2: repeated losses leave [-1, 1] (and [1/2, 2]) after finitely many rounds. -/
theorem riskTrajectory_loss_escapes {r β Si : ℝ} (hβ : 0 < β) (hS : 0 < Si)
    (o : OfferOutcome) (ho : learnDelta o = -3) :
    ∃ k : ℕ, riskTrajectory r β Si o k < -1 ∧ riskTrajectory r β Si o k < 1 / 2 := by
  obtain ⟨k, hk⟩ := riskTrajectory_loss_lt (r := r) hβ hS o ho (-1)
  exact ⟨k, hk, by linarith⟩

/-- X2: repeated wins leave [-1, 1] (and [1/2, 2]) after finitely many rounds. -/
theorem riskTrajectory_win_escapes {r β Si : ℝ} (hβ : 0 < β) (hS : 0 < Si)
    (o : OfferOutcome) (ho : learnDelta o = 3) :
    ∃ k : ℕ, 1 < riskTrajectory r β Si o k ∧ 2 < riskTrajectory r β Si o k := by
  obtain ⟨k, hk⟩ := riskTrajectory_win_gt (r := r) hβ hS o ho 2
  exact ⟨k, by linarith, hk⟩

/-- X2: explicit round bound for repeated losses from a start in [-1, 1]. -/
noncomputable def lossRoundBound (β Si : ℝ) : ℕ :=
  ⌈((2 : ℕ) : ℝ) / (β * Si)⌉₊ + 1

/-- X2: explicit round bound for repeated wins from a start in [-1, 1]. -/
noncomputable def winRoundBound (β Si : ℝ) : ℕ :=
  ⌈1 / (β * Si)⌉₊ + 1

theorem lossRoundBound_ge {β Si : ℝ} (hβ : 0 < β) (hS : 0 < Si) :
    ((2 : ℕ) : ℝ) / (β * Si) ≤ (lossRoundBound β Si : ℝ) := by
  unfold lossRoundBound
  push_cast
  have := Nat.le_ceil (((2 : ℕ) : ℝ) / (β * Si))
  linarith

theorem winRoundBound_ge {β Si : ℝ} (hβ : 0 < β) (hS : 0 < Si) :
    1 / (β * Si) ≤ (winRoundBound β Si : ℝ) := by
  unfold winRoundBound
  push_cast
  have := Nat.le_ceil (1 / (β * Si))
  linarith

/-- X2: explicit bound: from any start r ≤ 1, repeated losses are below -1 at the round lossRoundBound. -/
theorem riskTrajectory_loss_below_bound {r β Si : ℝ} (hβ : 0 < β) (hS : 0 < Si)
    (hr : r ≤ 1) (o : OfferOutcome) (ho : learnDelta o = -3) :
    riskTrajectory r β Si o (lossRoundBound β Si) < -1 := by
  rw [riskTrajectory_closed_form, ho]
  have hc : 0 < β * Si := mul_pos hβ hS
  set K : ℝ := (lossRoundBound β Si : ℝ) with hK
  have hKb := lossRoundBound_ge hβ hS
  have hK1 : (1 : ℝ) ≤ K := by
    rw [hK]; unfold lossRoundBound; push_cast
    have : (0 : ℝ) ≤ (⌈((2 : ℕ) : ℝ) / (β * Si)⌉₊ : ℝ) := Nat.cast_nonneg _
    linarith
  have h2 : ((2 : ℕ) : ℝ) ≤ K * (β * Si) := (div_le_iff₀ hc).mp hKb
  have hKK : K ≤ K * K := by nlinarith
  push_cast at h2 ⊢
  nlinarith

/-- X2: explicit bound: from any start r ≥ -1, repeated wins are above 1 at the round winRoundBound. -/
theorem riskTrajectory_win_above_bound {r β Si : ℝ} (hβ : 0 < β) (hS : 0 < Si)
    (hr : -1 ≤ r) (o : OfferOutcome) (ho : learnDelta o = 3) :
    1 < riskTrajectory r β Si o (winRoundBound β Si) := by
  rw [riskTrajectory_closed_form, ho]
  have hc : 0 < β * Si := mul_pos hβ hS
  set K : ℝ := (winRoundBound β Si : ℝ) with hK
  have hKb := winRoundBound_ge hβ hS
  have hK1 : (1 : ℝ) ≤ K := by
    rw [hK]; unfold winRoundBound; push_cast
    have : (0 : ℝ) ≤ (⌈1 / (β * Si)⌉₊ : ℝ) := Nat.cast_nonneg _
    linarith
  have h2 : 1 ≤ K * (β * Si) := (div_le_iff₀ hc).mp hKb
  have hKK : K ≤ K * K := by nlinarith
  push_cast at h2 ⊢
  nlinarith

/-- X2 (b): the clamped update always lands in [1/2, 2]. -/
theorem updateRiskClamped_mem_Icc (r β Si : ℝ) (L : ℤ) :
    1 / ((2 : ℕ) : ℝ) ≤ updateRiskClamped r β Si L ∧
      updateRiskClamped r β Si L ≤ ((2 : ℕ) : ℝ) := by
  unfold updateRiskClamped
  refine ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- X2 (a): the clamped update agrees with Eq. 7 when the Eq. 7 result is in [1/2, 2]. -/
theorem updateRiskClamped_eq_updateRisk {r β Si : ℝ} {L : ℤ}
    (h1 : 1 / ((2 : ℕ) : ℝ) ≤ updateRisk r β Si L)
    (h2 : updateRisk r β Si L ≤ ((2 : ℕ) : ℝ)) :
    updateRiskClamped r β Si L = updateRisk r β Si L := by
  unfold updateRiskClamped
  rw [min_eq_right h2, max_eq_right h1]

/-- X2 (b): the clamped trajectory stays in [1/2, 2] after every round k ≥ 1, for every β, S_i, r and outcome. -/
theorem riskTrajectoryClamped_mem_Icc (r β Si : ℝ) (o : OfferOutcome) (k : ℕ) :
    1 / ((2 : ℕ) : ℝ) ≤ riskTrajectoryClamped r β Si o (k + 1) ∧
      riskTrajectoryClamped r β Si o (k + 1) ≤ ((2 : ℕ) : ℝ) :=
  updateRiskClamped_mem_Icc _ _ _ _

/-! ## Robust risk score and risk factor -/

/-- Clamp a real number to [-1, 1]. -/
noncomputable def clampUnit (x : ℝ) : ℝ := max (-1) (min 1 x)

theorem clampUnit_mem (x : ℝ) : -1 ≤ clampUnit x ∧ clampUnit x ≤ 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clampUnit_eq_self {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) : clampUnit x = x := by
  unfold clampUnit; rw [min_eq_right h2, max_eq_right h1]

/--
Robust risk score: 0 (risk neutral) when S_max ≤ S_min, otherwise the Eq. 5 score clamped to [-1, 1].
-/
noncomputable def riskScoreRobust (Sact Smax Smin : ℝ) : ℝ :=
  if Smax ≤ Smin then 0 else clampUnit (riskScore Sact Smax Smin)

/-- Robust risk factor: Eq. 6 applied to the argument clamped to [-1, 1]. -/
noncomputable def riskFactorRobust (R : ℝ) : ℝ :=
  riskFactor (clampUnit R)

/-- (a): the robust risk score agrees with Eq. 5 when S_min ≤ S_act ≤ S_max and S_min < S_max. -/
theorem riskScoreRobust_eq_riskScore {Sact Smax Smin : ℝ}
    (hmin : Smin ≤ Sact) (hmax : Sact ≤ Smax) (hlt : Smin < Smax) :
    riskScoreRobust Sact Smax Smin = riskScore Sact Smax Smin := by
  unfold riskScoreRobust
  rw [ite_eq_right (not_le.mpr hlt)]
  have h := riskScore_mem_Icc hmin hmax hlt
  exact clampUnit_eq_self h.1 h.2

/-- (b): the robust risk score lies in [-1, 1] unconditionally. -/
theorem riskScoreRobust_mem_Icc (Sact Smax Smin : ℝ) :
    -1 ≤ riskScoreRobust Sact Smax Smin ∧ riskScoreRobust Sact Smax Smin ≤ 1 := by
  unfold riskScoreRobust
  split_ifs
  · norm_num
  · exact clampUnit_mem _

/-- (a): the robust risk factor agrees with Eq. 6 when R ∈ [-1, 1]. -/
theorem riskFactorRobust_eq_riskFactor {R : ℝ} (h1 : -1 ≤ R) (h2 : R ≤ 1) :
    riskFactorRobust R = riskFactor R := by
  unfold riskFactorRobust
  rw [clampUnit_eq_self h1 h2]

/-- (b): the robust risk factor lies in [1/2, 2] unconditionally. -/
theorem riskFactorRobust_mem_Icc (R : ℝ) :
    1 / ((2 : ℕ) : ℝ) ≤ riskFactorRobust R ∧ riskFactorRobust R ≤ ((2 : ℕ) : ℝ) := by
  have h := clampUnit_mem R
  have := riskFactor_mem_Icc h.1 h.2
  unfold riskFactorRobust
  constructor
  · have h2 := this.1
    push_cast at h2 ⊢
    linarith
  · have h2 := this.2
    push_cast at h2 ⊢
    linarith

/-! ## Robust status-quo probability -/

/-- Clamp a real number to [0, 1]. -/
noncomputable def clampProb (x : ℝ) : ℝ := max 0 (min 1 x)

theorem clampProb_mem (x : ℝ) : 0 ≤ clampProb x ∧ clampProb x ≤ 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clampProb_eq_self {x : ℝ} (h1 : 0 ≤ x) (h2 : x ≤ 1) : clampProb x = x := by
  unfold clampProb; rw [min_eq_right h2, max_eq_right h1]

/-- Robust status-quo probability: the refined product with every S_k and P_k clamped to [0, 1]. -/
noncomputable def probStatusQuoRobust {n : ℕ} (S P : Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∏ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j),
    (clampProb (S k) * clampProb (P k) + (1 - clampProb (S k)))

/-- (a): the robust status-quo probability agrees with the refined one when all S_k, P_k ∈ [0, 1]. -/
theorem probStatusQuoRobust_eq_probStatusQuo {n : ℕ} (S P : Fin n → ℝ) (i j : Fin n)
    (hS : ∀ k, k ≠ i → k ≠ j → 0 ≤ S k ∧ S k ≤ 1)
    (hP : ∀ k, k ≠ i → k ≠ j → 0 ≤ P k ∧ P k ≤ 1) :
    probStatusQuoRobust S P i j = probStatusQuo S P i j := by
  unfold probStatusQuoRobust probStatusQuo
  refine Finset.prod_congr rfl fun k hk => ?_
  obtain ⟨_, hi, hj⟩ := Finset.mem_filter.mp hk
  rw [clampProb_eq_self (hS k hi hj).1 (hS k hi hj).2,
    clampProb_eq_self (hP k hi hj).1 (hP k hi hj).2]

/-- (b): the robust status-quo probability lies in [0, 1] unconditionally. -/
theorem probStatusQuoRobust_mem_Icc {n : ℕ} (S P : Fin n → ℝ) (i j : Fin n) :
    0 ≤ probStatusQuoRobust S P i j ∧ probStatusQuoRobust S P i j ≤ 1 := by
  unfold probStatusQuoRobust
  exact probStatusQuo_mem_Icc (fun k => clampProb (S k)) (fun k => clampProb (P k)) i j
    (fun k _ _ => clampProb_mem (S k)) (fun k _ _ => clampProb_mem (P k))

/-! ## Robust component utilities and normalized distance -/

/-- Robust normalized distance |x_i - x_j| / span: 0 when the span is not positive, clamped to [0, 1]. -/
noncomputable def normDistRobust (xi xj span : ℝ) : ℝ :=
  if 0 < span then clampProb (|xi - xj| / span) else 0

theorem normDistRobust_mem (xi xj span : ℝ) :
    0 ≤ normDistRobust xi xj span ∧ normDistRobust xi xj span ≤ 1 := by
  unfold normDistRobust
  split_ifs
  · exact clampProb_mem _
  · norm_num

/-- (a): the robust normalized distance equals |x_i - x_j| / span when the span is positive and the positions lie within it. -/
theorem normDistRobust_eq {xi xj span : ℝ} (h : 0 < span) (hd : |xi - xj| ≤ span) :
    normDistRobust xi xj span = |xi - xj| / span := by
  unfold normDistRobust
  rw [ite_eq_left h]
  exact clampProb_eq_self (div_nonneg (abs_nonneg _) h.le) ((div_le_one h).mpr hd)

/-- Robust utility map: base clamped to [0, 1] and exponent clamped to [1/2, 2]. -/
noncomputable def utilBaseRobust (b r : ℝ) : ℝ :=
  utilBase (clampProb b) (max (1 / ((2 : ℕ) : ℝ)) (min ((2 : ℕ) : ℝ) r))

theorem clampExp_pos (r : ℝ) :
    0 < max (1 / ((2 : ℕ) : ℝ)) (min ((2 : ℕ) : ℝ) r) :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem clampExp_eq_self {r : ℝ} (h1 : 1 / ((2 : ℕ) : ℝ) ≤ r) (h2 : r ≤ ((2 : ℕ) : ℝ)) :
    max (1 / ((2 : ℕ) : ℝ)) (min ((2 : ℕ) : ℝ) r) = r := by
  rw [min_eq_right h2, max_eq_right h1]

/-- (b): the robust utility map lies in [-2, 2] unconditionally. -/
theorem utilBaseRobust_bounds (b r : ℝ) :
    -((2 : ℕ) : ℝ) ≤ utilBaseRobust b r ∧ utilBaseRobust b r ≤ ((2 : ℕ) : ℝ) := by
  have hb := clampProb_mem b
  have h := utilBase_bounds hb.1 hb.2 (clampExp_pos r)
  exact h

/-- (a): the robust utility map agrees with u(b, r) when b ∈ [0, 1] and r ∈ [1/2, 2]. -/
theorem utilBaseRobust_eq_utilBase {b r : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hr1 : 1 / ((2 : ℕ) : ℝ) ≤ r) (hr2 : r ≤ ((2 : ℕ) : ℝ)) :
    utilBaseRobust b r = utilBase b r := by
  unfold utilBaseRobust
  rw [clampProb_eq_self hb0 hb1, clampExp_eq_self hr1 hr2]

noncomputable def utilSuccessRobust (d r : ℝ) : ℝ :=
  utilBaseRobust (1 / ((2 : ℕ) : ℝ) - 1 / ((2 : ℕ) : ℝ) * d) r

noncomputable def utilFailRobust (d r : ℝ) : ℝ :=
  utilBaseRobust (1 / ((2 : ℕ) : ℝ) + 1 / ((2 : ℕ) : ℝ) * d) r

noncomputable def utilStatusQuoRobust (r : ℝ) : ℝ :=
  utilBaseRobust (1 / ((2 : ℕ) : ℝ)) r

/-- Robust improvement base: 1/2 when the span is not positive, otherwise clamped to [0, 1/2]. -/
noncomputable def betterBaseRobust (xi xj μ span : ℝ) : ℝ :=
  if 0 < span then
    max 0 (min (1 / ((2 : ℕ) : ℝ)) (betterBase xi xj μ span))
  else 1 / ((2 : ℕ) : ℝ)

/-- Robust worsening base: 1/2 when the span is not positive, otherwise clamped to [1/2, 1]. -/
noncomputable def worseBaseRobust (xi xj μ span : ℝ) : ℝ :=
  if 0 < span then
    max (1 / ((2 : ℕ) : ℝ)) (min 1 (worseBase xi xj μ span))
  else 1 / ((2 : ℕ) : ℝ)

noncomputable def utilBetterRobust (xi xj μ span r : ℝ) : ℝ :=
  utilBaseRobust (betterBaseRobust xi xj μ span) r

noncomputable def utilWorseRobust (xi xj μ span r : ℝ) : ℝ :=
  utilBaseRobust (worseBaseRobust xi xj μ span) r

theorem betterBaseRobust_mem (xi xj μ span : ℝ) :
    0 ≤ betterBaseRobust xi xj μ span ∧ betterBaseRobust xi xj μ span ≤ 1 := by
  unfold betterBaseRobust
  split_ifs
  · refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
    exact le_trans (min_le_left _ _) (by norm_num)
  · norm_num

theorem worseBaseRobust_mem (xi xj μ span : ℝ) :
    0 ≤ worseBaseRobust xi xj μ span ∧ worseBaseRobust xi xj μ span ≤ 1 := by
  unfold worseBaseRobust
  split_ifs
  · refine ⟨le_trans (by norm_num) (le_max_left _ _), max_le (by norm_num) (min_le_left _ _)⟩
  · norm_num

/-- (a): the robust improvement base agrees with the refined base under the hypotheses of T11. -/
theorem betterBaseRobust_eq_betterBase {xmin xmax xi xj μ : ℝ} (hspan : 0 < xmax - xmin)
    (hi : xmin ≤ xi ∧ xi ≤ xmax) (hj : xmin ≤ xj ∧ xj ≤ xmax) (hμ : xmin ≤ μ ∧ μ ≤ xmax) :
    betterBaseRobust xi xj μ (xmax - xmin) = betterBase xi xj μ (xmax - xmin) := by
  have hb := betterBase_mem_Icc hspan hi hj hμ
  unfold betterBaseRobust
  rw [ite_eq_left hspan]
  have h2 := hb.2
  have h1 := hb.1
  push_cast at h2 h1 ⊢
  rw [min_eq_right h2, max_eq_right h1]

/-- (a): the robust worsening base agrees with the refined base under the hypotheses of T11. -/
theorem worseBaseRobust_eq_worseBase {xmin xmax xi xj μ : ℝ} (hspan : 0 < xmax - xmin)
    (hi : xmin ≤ xi ∧ xi ≤ xmax) (hj : xmin ≤ xj ∧ xj ≤ xmax) (hμ : xmin ≤ μ ∧ μ ≤ xmax) :
    worseBaseRobust xi xj μ (xmax - xmin) = worseBase xi xj μ (xmax - xmin) := by
  have hb := worseBase_mem_Icc hspan hi hj hμ
  unfold worseBaseRobust
  rw [ite_eq_left hspan]
  have h2 := hb.2
  have h1 := hb.1
  push_cast at h1 h2 ⊢
  rw [min_eq_right h2, max_eq_right h1]

/-- (a): robust success utility agrees with U_si when d ∈ [0, 1] and r ∈ [1/2, 2]. -/
theorem utilSuccessRobust_eq {d r : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hr1 : 1 / ((2 : ℕ) : ℝ) ≤ r) (hr2 : r ≤ ((2 : ℕ) : ℝ)) :
    utilSuccessRobust d r = utilSuccess d r := by
  unfold utilSuccessRobust utilSuccess
  apply utilBaseRobust_eq_utilBase _ _ hr1 hr2 <;> linarith

/-- (a): robust failure utility agrees with U_fi when d ∈ [0, 1] and r ∈ [1/2, 2]. -/
theorem utilFailRobust_eq {d r : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hr1 : 1 / ((2 : ℕ) : ℝ) ≤ r) (hr2 : r ≤ ((2 : ℕ) : ℝ)) :
    utilFailRobust d r = utilFail d r := by
  unfold utilFailRobust utilFail
  apply utilBaseRobust_eq_utilBase _ _ hr1 hr2 <;> linarith

/-- (a): robust status-quo utility agrees with U_sq when r ∈ [1/2, 2]. -/
theorem utilStatusQuoRobust_eq {r : ℝ}
    (hr1 : 1 / ((2 : ℕ) : ℝ) ≤ r) (hr2 : r ≤ ((2 : ℕ) : ℝ)) :
    utilStatusQuoRobust r = utilStatusQuo r :=
  utilBaseRobust_eq_utilBase (by norm_num) (by norm_num) hr1 hr2

/-- (b): all robust component utilities lie in [-2, 2] unconditionally. -/
theorem robust_utilities_bounds (d r xi xj μ span : ℝ) :
    (-((2 : ℕ) : ℝ) ≤ utilSuccessRobust d r ∧ utilSuccessRobust d r ≤ ((2 : ℕ) : ℝ)) ∧
    (-((2 : ℕ) : ℝ) ≤ utilFailRobust d r ∧ utilFailRobust d r ≤ ((2 : ℕ) : ℝ)) ∧
    (-((2 : ℕ) : ℝ) ≤ utilStatusQuoRobust r ∧ utilStatusQuoRobust r ≤ ((2 : ℕ) : ℝ)) ∧
    (-((2 : ℕ) : ℝ) ≤ utilBetterRobust xi xj μ span r ∧
      utilBetterRobust xi xj μ span r ≤ ((2 : ℕ) : ℝ)) ∧
    (-((2 : ℕ) : ℝ) ≤ utilWorseRobust xi xj μ span r ∧
      utilWorseRobust xi xj μ span r ≤ ((2 : ℕ) : ℝ)) :=
  ⟨utilBaseRobust_bounds _ _, utilBaseRobust_bounds _ _, utilBaseRobust_bounds _ _,
    utilBaseRobust_bounds _ _, utilBaseRobust_bounds _ _⟩

/-! ## X5. Expected utility with the perceived exponent r_ji (Eq. 3) -/

/--
X5: Perceived expected utility (Eq. 3): the expected-utility formula with every component
utility evaluated at the perceived exponent r_ji.
-/
noncomputable def perceivedExpectedUtility
    (Sj P Q T d rji xi xj μ span : ℝ) : ℝ :=
  expectedUtility Sj P Q T (utilSuccess d rji) (utilFail d rji) (utilStatusQuo rji)
    (utilBetter xi xj μ span rji) (utilWorse xi xj μ span rji)

/-- X5: the perceived expected utility is the generic formula at the perceived components. -/
theorem perceivedExpectedUtility_eq (Sj P Q T d rji xi xj μ span : ℝ) :
    perceivedExpectedUtility Sj P Q T d rji xi xj μ span =
      expectedUtility Sj P Q T (utilSuccess d rji) (utilFail d rji) (utilStatusQuo rji)
        (utilBetter xi xj μ span rji) (utilWorse xi xj μ span rji) := rfl

/-- X5: at risk neutrality r_ji = 1, the perceived expected utility is 2 d (2 S_j P + 1 - 2 S_j) - (1 - Q) (T U_bi + (1 - T) U_wi), with U_bi, U_wi at exponent 1. -/
theorem perceivedExpectedUtility_risk_neutral (Sj P Q T d xi xj μ span : ℝ) :
    perceivedExpectedUtility Sj P Q T d 1 xi xj μ span =
      2 * d * (((2 : ℕ) : ℝ) * Sj * P + 1 - ((2 : ℕ) : ℝ) * Sj) -
        (1 - Q) * (T * utilBetter xi xj μ span 1 + (1 - T) * utilWorse xi xj μ span 1) := by
  unfold perceivedExpectedUtility expectedUtility
  rw [utilSuccess_one, utilFail_one, utilStatusQuo_one]
  push_cast
  ring

/-- X5: a self-challenge (d = 0) under status quo (Q = 1) has zero perceived expected utility. -/
theorem perceivedExpectedUtility_self_statusQuo (Sj P T rji xi xj μ span : ℝ) :
    perceivedExpectedUtility Sj P 1 T 0 rji xi xj μ span = 0 :=
  expectedUtility_self_statusQuo Sj P T rji _ _

/-- X5: the perceived expected utility is non-decreasing in P when S_j ≥ 0 and d ∈ [0, 1], r_ji > 0. -/
theorem perceivedExpectedUtility_mono_P {Sj P₁ P₂ Q T d rji xi xj μ span : ℝ}
    (hS : 0 ≤ Sj) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hr : 0 < rji) (hP : P₁ ≤ P₂) :
    perceivedExpectedUtility Sj P₁ Q T d rji xi xj μ span ≤
      perceivedExpectedUtility Sj P₂ Q T d rji xi xj μ span := by
  unfold perceivedExpectedUtility
  exact expectedUtility_mono_P hS (le_trans (util_ordering hd0 hd1 hr).2.1
    (util_ordering hd0 hd1 hr).2.2.1) hP

/-! ## Robust pipeline -/

/-- Clamp salience to [0, 1]. -/
noncomputable def clampSalience (s : ℝ) : ℝ := clampProb s

/-- Clamp a probability to [0, 1]. -/
noncomputable def clampProbability (x : ℝ) : ℝ := clampProb x

/-- Clamp the positive-change indicator to [0, 1]. -/
noncomputable def probPositiveChangeRobust (xi xj μ : ℝ) : ℝ :=
  clampProb (probPositiveChange xi xj μ)

theorem probPositiveChangeRobust_eq (xi xj μ : ℝ) :
    probPositiveChangeRobust xi xj μ = probPositiveChange xi xj μ := by
  unfold probPositiveChangeRobust probPositiveChange
  split_ifs <;> simp [clampProb]

/--
Robust expected utility: the generic formula with salience, probabilities, and component
utilities clamped to their ranges.
-/
noncomputable def expectedUtilityRobust (Sj P Q T Usi Ufi Usq Ubi Uwi : ℝ) : ℝ :=
  expectedUtility (clampSalience Sj) (clampProbability P) (clampProbability Q)
    (clampProbability T) (max (-((2 : ℕ) : ℝ)) (min ((2 : ℕ) : ℝ) Usi))
    (max (-((2 : ℕ) : ℝ)) (min ((2 : ℕ) : ℝ) Ufi))
    (max (-((2 : ℕ) : ℝ)) (min ((2 : ℕ) : ℝ) Usq))
    (max (-((2 : ℕ) : ℝ)) (min ((2 : ℕ) : ℝ) Ubi))
    (max (-((2 : ℕ) : ℝ)) (min ((2 : ℕ) : ℝ) Uwi))

/-- The full robust pipeline value for a challenge of j by i. -/
noncomputable def robustPipelineEU {n : ℕ} (p : Profile n) (span : ℝ)
    (S Pext : Fin n → ℝ) (i j : Fin n) (μ r : ℝ) : ℝ :=
  let d := normDistRobust (p.pos i) (p.pos j) span
  expectedUtility (clampSalience (p.sal j)) (probSuccessRobust p i j)
    (probStatusQuoRobust S Pext i j) (probPositiveChange (p.pos i) (p.pos j) μ)
    (utilSuccessRobust d r) (utilFailRobust d r) (utilStatusQuoRobust r)
    (utilBetterRobust (p.pos i) (p.pos j) μ span r)
    (utilWorseRobust (p.pos i) (p.pos j) μ span r)


theorem clampRange_mem (x : ℝ) :
    -((2 : ℕ) : ℝ) ≤ max (-((2 : ℕ) : ℝ)) (min ((2 : ℕ) : ℝ) x) ∧
      max (-((2 : ℕ) : ℝ)) (min ((2 : ℕ) : ℝ) x) ≤ ((2 : ℕ) : ℝ) :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- (c): the expected-utility formula maps inputs in range to [-4, 4]. -/
theorem convex_bounds {a b w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (ha1 : -((2 : ℕ) : ℝ) ≤ a) (ha2 : a ≤ ((2 : ℕ) : ℝ))
    (hb1 : -((2 : ℕ) : ℝ) ≤ b) (hb2 : b ≤ ((2 : ℕ) : ℝ)) :
    -((2 : ℕ) : ℝ) ≤ w * a + (1 - w) * b ∧ w * a + (1 - w) * b ≤ ((2 : ℕ) : ℝ) := by
  push_cast at ha1 ha2 hb1 hb2 ⊢
  constructor
  · nlinarith [mul_nonneg hw0 (by linarith : (0 : ℝ) ≤ a + 2),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - w) (by linarith : (0 : ℝ) ≤ b + 2)]
  · nlinarith [mul_nonneg hw0 (by linarith : (0 : ℝ) ≤ 2 - a),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - w) (by linarith : (0 : ℝ) ≤ 2 - b)]

/-- (c): the expected-utility formula maps inputs in range to [-4, 4]. -/
theorem expectedUtility_bounds {Sj P Q T Usi Ufi Usq Ubi Uwi : ℝ}
    (hS0 : 0 ≤ Sj) (hS1 : Sj ≤ 1) (hP0 : 0 ≤ P) (hP1 : P ≤ 1)
    (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (hsi : -((2 : ℕ) : ℝ) ≤ Usi ∧ Usi ≤ ((2 : ℕ) : ℝ))
    (hfi : -((2 : ℕ) : ℝ) ≤ Ufi ∧ Ufi ≤ ((2 : ℕ) : ℝ))
    (hsq : -((2 : ℕ) : ℝ) ≤ Usq ∧ Usq ≤ ((2 : ℕ) : ℝ))
    (hbi : -((2 : ℕ) : ℝ) ≤ Ubi ∧ Ubi ≤ ((2 : ℕ) : ℝ))
    (hwi : -((2 : ℕ) : ℝ) ≤ Uwi ∧ Uwi ≤ ((2 : ℕ) : ℝ)) :
    -((4 : ℕ) : ℝ) ≤ expectedUtility Sj P Q T Usi Ufi Usq Ubi Uwi ∧
      expectedUtility Sj P Q T Usi Ufi Usq Ubi Uwi ≤ ((4 : ℕ) : ℝ) := by
  have hA := convex_bounds hP0 hP1 hsi.1 hsi.2 hfi.1 hfi.2
  have hB := convex_bounds hS0 hS1 hA.1 hA.2 hsi.1 hsi.2
  have hC := convex_bounds hT0 hT1 hbi.1 hbi.2 hwi.1 hwi.2
  have hD := convex_bounds hQ0 hQ1 hsq.1 hsq.2 hC.1 hC.2
  have key : expectedUtility Sj P Q T Usi Ufi Usq Ubi Uwi =
      (Sj * (P * Usi + (1 - P) * Ufi) + (1 - Sj) * Usi) -
      (Q * Usq + (1 - Q) * (T * Ubi + (1 - T) * Uwi)) := by
    unfold expectedUtility; ring
  rw [key]
  push_cast at hB hD ⊢
  constructor <;> linarith [hB.1, hB.2, hD.1, hD.2]

/-- (b): the robust expected utility lies in [-4, 4] unconditionally. -/
theorem expectedUtilityRobust_bounds (Sj P Q T Usi Ufi Usq Ubi Uwi : ℝ) :
    -((4 : ℕ) : ℝ) ≤ expectedUtilityRobust Sj P Q T Usi Ufi Usq Ubi Uwi ∧
      expectedUtilityRobust Sj P Q T Usi Ufi Usq Ubi Uwi ≤ ((4 : ℕ) : ℝ) := by
  unfold expectedUtilityRobust clampSalience clampProbability
  exact expectedUtility_bounds (clampProb_mem Sj).1 (clampProb_mem Sj).2
    (clampProb_mem P).1 (clampProb_mem P).2 (clampProb_mem Q).1 (clampProb_mem Q).2
    (clampProb_mem T).1 (clampProb_mem T).2 (clampRange_mem Usi) (clampRange_mem Ufi)
    (clampRange_mem Usq) (clampRange_mem Ubi) (clampRange_mem Uwi)

/-- (c): the full robust pipeline lands in [-4, 4] with no hypotheses. -/
theorem robustPipelineEU_bounds {n : ℕ} (p : Profile n) (span : ℝ)
    (S Pext : Fin n → ℝ) (i j : Fin n) (μ r : ℝ) :
    -((4 : ℕ) : ℝ) ≤ robustPipelineEU p span S Pext i j μ r ∧
      robustPipelineEU p span S Pext i j μ r ≤ ((4 : ℕ) : ℝ) := by
  unfold robustPipelineEU
  simp only
  have hsj := clampProb_mem (p.sal j)
  have hP := probSuccessRobust_mem_Icc p i j
  have hQ := probStatusQuoRobust_mem_Icc S Pext i j
  have hT := probPositiveChange_zero_or_one (p.pos i) (p.pos j) μ
  have hT' : 0 ≤ probPositiveChange (p.pos i) (p.pos j) μ ∧
      probPositiveChange (p.pos i) (p.pos j) μ ≤ 1 := by
    rcases hT with h | h <;> rw [h] <;> norm_num
  have hu := robust_utilities_bounds (normDistRobust (p.pos i) (p.pos j) span) r
    (p.pos i) (p.pos j) μ span
  exact expectedUtility_bounds hsj.1 hsj.2 hP.1 hP.2 hQ.1 hQ.2 hT'.1 hT'.2
    hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2


/-! ## X7. Boundary cases: explicit guards and stronger results -/

/-- X7: the empty profile, with no players. -/
def emptyProfile : Profile 0 where
  pos := Fin.elim0
  cap := Fin.elim0
  sal := Fin.elim0
  cap_nonneg := fun i => i.elim0
  sal_nonneg := fun i => i.elim0
  sal_le_one := fun i => i.elim0

/-- X7: the absolute-support sum of the empty profile is 0. -/
theorem absSupportSum_emptyProfile (i j : Fin 0) : absSupportSum emptyProfile i j = 0 := by
  unfold absSupportSum
  simp

/-- X7: on the empty profile the refined success probability is 0 in both directions. -/
theorem probSuccess_emptyProfile (i j : Fin 0) : probSuccess emptyProfile i j = 0 := by
  unfold probSuccess
  simp

/-- X7: on the empty profile the robust success probability is 1/2 in both directions. -/
theorem probSuccessRobust_emptyProfile (i j : Fin 0) :
    probSuccessRobust emptyProfile i j = 1 / ((2 : ℕ) : ℝ) :=
  probSuccessRobust_zero_denom _ _ _ (absSupportSum_emptyProfile i j)

/-- X7: for distinct players at the same position, the robust probability is 1/2. -/
theorem probSuccessRobust_of_pos_eq {n : ℕ} (p : Profile n) (i j : Fin n)
    (h : p.pos i = p.pos j) :
    probSuccessRobust p i j = 1 / ((2 : ℕ) : ℝ) :=
  probSuccessRobust_zero_denom p i j (absSupportSum_eq_zero_of_pos_eq p i j h)

/-- X7: when all voting weights are zero, the robust probability is 1/2. -/
theorem probSuccessRobust_of_weights_zero {n : ℕ} (p : Profile n) (i j : Fin n)
    (h : ∀ k, p.weight k = 0) :
    probSuccessRobust p i j = 1 / ((2 : ℕ) : ℝ) :=
  probSuccessRobust_zero_denom p i j (absSupportSum_eq_zero_of_weights_zero p i j h)

/-- X7, stronger: when all voting weights are zero, all players have the same weighted L¹ cost. -/
theorem weightedL1_eq_of_weights_zero {n : ℕ} (p : Profile n) (h : ∀ k, p.weight k = 0)
    (y z : ℝ) : weightedL1 p y = weightedL1 p z := by
  unfold weightedL1
  simp [h]

/-- X7: when all voting weights are zero, every position is a weighted median. -/
theorem isWeightedMedian_of_weights_zero {n : ℕ} (p : Profile n) (h : ∀ k, p.weight k = 0)
    (μ : ℝ) : IsWeightedMedian p μ := by
  unfold IsWeightedMedian
  simp [h, Profile.totalWeight]

/-- X7: when all voting weights are zero, the unnormalized vote is 0 for every pair of positions. -/
theorem unnormPairwiseVote_of_weights_zero {n : ℕ} (p : Profile n) (h : ∀ k, p.weight k = 0)
    (y z : ℝ) : unnormPairwiseVote p y z = 0 := by
  unfold unnormPairwiseVote
  simp [h]

/-- X7, stronger: when all voting weights are zero, the robust total support of every player is 0, for every span. -/
theorem totalSupportRobust_of_weights_zero {n : ℕ} (p : Profile n) (h : ∀ k, p.weight k = 0)
    (span : ℝ) (j : Fin n) : totalSupportRobust p span j = 0 := by
  unfold totalSupportRobust pairwiseVoteRobust
  simp [unnormPairwiseVote_of_weights_zero p h]

/-- X7: when no third party remains (at most two players), the robust status-quo probability is 1. -/
theorem probStatusQuoRobust_no_third_party {n : ℕ} (S P : Fin n → ℝ) (i j : Fin n)
    (h : Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j) = ∅) :
    probStatusQuoRobust S P i j = 1 := by
  unfold probStatusQuoRobust
  rw [h, Finset.prod_empty]

/-- X7, stronger: the robust risk score lies in [-1, 1] unconditionally, and equals 0 (risk neutral) when S_max ≤ S_min. -/
theorem riskScoreRobust_of_degenerate {Sact Smax Smin : ℝ} (h : Smax ≤ Smin) :
    riskScoreRobust Sact Smax Smin = 0 := by
  unfold riskScoreRobust
  rw [ite_eq_left h]

/-- X7: the robust perceived expected utility (Eq. 3) from robust pieces, with the utilities evaluated at the robust risk factor of the perceived score. -/
noncomputable def perceivedExpectedUtilityRobust {n : ℕ} (p : Profile n) (span : ℝ)
    (S Pext : Fin n → ℝ) (i j : Fin n) (μ Rji : ℝ) : ℝ :=
  let d := normDistRobust (p.pos i) (p.pos j) span
  let r := riskFactorRobust Rji
  expectedUtility (clampSalience (p.sal j)) (probSuccessRobust p i j)
    (probStatusQuoRobust S Pext i j) (probPositiveChange (p.pos i) (p.pos j) μ)
    (utilSuccessRobust d r) (utilFailRobust d r) (utilStatusQuoRobust r)
    (utilBetterRobust (p.pos i) (p.pos j) μ span r)
    (utilWorseRobust (p.pos i) (p.pos j) μ span r)

/-- X7 (c): the robust perceived expected utility lies in [-4, 4] with no hypotheses. -/
theorem perceivedExpectedUtilityRobust_bounds {n : ℕ} (p : Profile n) (span : ℝ)
    (S Pext : Fin n → ℝ) (i j : Fin n) (μ Rji : ℝ) :
    -((4 : ℕ) : ℝ) ≤ perceivedExpectedUtilityRobust p span S Pext i j μ Rji ∧
      perceivedExpectedUtilityRobust p span S Pext i j μ Rji ≤ ((4 : ℕ) : ℝ) :=
  robustPipelineEU_bounds p span S Pext i j μ (riskFactorRobust Rji)


end Bargaining
