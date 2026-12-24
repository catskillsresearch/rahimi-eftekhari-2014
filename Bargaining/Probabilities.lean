module

public import Bargaining.Basic

@[expose] public section

open scoped BigOperators Classical

namespace Bargaining

/-!
# Transition Probabilities (`Bargaining/Probabilities.lean`)

Formalizes items `D4`, `T5`, `T6`, `D5`, `T7`, `T8`, `D6`, and `T9` from
`source_paraphrase.md`, including Lean counterexamples to the printed Eq. (4) and
Section 2.5 status-quo probability formulas, together with their refined versions.
-/

/-- Player k's net support a_k(i, j) = c_k s_k (|x_k - x_j| - |x_k - x_i|) for i over j. -/
def netSupport {n : ℕ} (p : Profile n) (i j k : Fin n) : ℝ :=
  p.weight k * (|p.pos k - p.pos j| - |p.pos k - p.pos i|)

theorem netSupport_antisymm {n : ℕ} (p : Profile n) (i j k : Fin n) :
    netSupport p i j k = -netSupport p j i k := by
  unfold netSupport
  ring

/--
`D4` (Printed Eq. 4): Probability of success without absolute value in the denominator.
Paraphrase: "P_printed(i, j) = (∑_{k : a_k > 0} a_k) / (∑_k a_k)."
-/
noncomputable def probSuccessPrinted {n : ℕ} (p : Profile n) (i j : Fin n) : ℝ :=
  (∑ k ∈ Finset.univ.filter (fun k => 0 < netSupport p i j k), netSupport p i j k) /
  (∑ k : Fin n, netSupport p i j k)

/--
`D4` (Refined Eq. 4): Probability of success with absolute values in the denominator.
Paraphrase: "P_ref(i, j) = (∑_{k : a_k > 0} a_k) / (∑_k |a_k|)."
-/
noncomputable def probSuccess {n : ℕ} (p : Profile n) (i j : Fin n) : ℝ :=
  (∑ k ∈ Finset.univ.filter (fun k => 0 < netSupport p i j k), netSupport p i j k) /
  (∑ k : Fin n, |netSupport p i j k|)

/--
`T5` (Counterexample 1 to printed Eq. 4): P_printed can strictly exceed 1.
Paraphrase: "With two players having c = (2, 1), s = (1, 1), x = (0, 1),
P_printed(0, 1) = 2 > 1."
-/
theorem probSuccessPrinted_gt_one_counterexample :
    ∃ (p : Profile 2) (i j : Fin 2), 1 < probSuccessPrinted p i j := by
  let p : Profile 2 := {
    pos := ![0, 1]
    cap := ![2, 1]
    sal := ![1, 1]
    cap_nonneg := by intro k; fin_cases k <;> norm_num
    sal_nonneg := by intro k; fin_cases k <;> norm_num
    sal_le_one := by intro k; fin_cases k <;> norm_num
  }
  refine ⟨p, 0, 1, ?_⟩
  unfold probSuccessPrinted netSupport Profile.weight
  rw [Fin.sum_univ_two]
  have hfilt :
      Finset.univ.filter (fun k : Fin 2 =>
        0 < p.cap k * p.sal k * (|p.pos k - p.pos 1| - |p.pos k - p.pos 0|)) = {0} := by
    ext k
    fin_cases k <;> simp [p]
  rw [hfilt, Finset.sum_singleton]
  simp [p]
  norm_num

/--
`T5` (Counterexample 2 to printed Eq. 4): P_printed can be negative.
Paraphrase: "With c = (1, 2), s = (1, 1), x = (0, 1), P_printed(0, 1) = -1 < 0."
-/
theorem probSuccessPrinted_neg_counterexample :
    ∃ (p : Profile 2) (i j : Fin 2), probSuccessPrinted p i j < 0 := by
  let p : Profile 2 := {
    pos := ![0, 1]
    cap := ![1, 2]
    sal := ![1, 1]
    cap_nonneg := by intro k; fin_cases k <;> norm_num
    sal_nonneg := by intro k; fin_cases k <;> norm_num
    sal_le_one := by intro k; fin_cases k <;> norm_num
  }
  refine ⟨p, 0, 1, ?_⟩
  unfold probSuccessPrinted netSupport Profile.weight
  rw [Fin.sum_univ_two]
  have hfilt :
      Finset.univ.filter (fun k : Fin 2 =>
        0 < p.cap k * p.sal k * (|p.pos k - p.pos 1| - |p.pos k - p.pos 0|)) = {0} := by
    ext k
    fin_cases k <;> simp [p]
  rw [hfilt, Finset.sum_singleton]
  simp [p]

/--
`T5` (Counterexample 3 to printed Eq. 4): Printed denominator vanishes despite nonzero support.
Paraphrase: "With c = (1, 1), s = (1, 1), x = (0, 1), the printed denominator is 0
despite nonzero support."
-/
theorem probSuccessPrinted_zero_denom_counterexample :
    ∃ (p : Profile 2) (i j : Fin 2),
      (0 < ∑ k : Fin 2, |netSupport p i j k|) ∧
      (∑ k : Fin 2, netSupport p i j k) = 0 := by
  let p : Profile 2 := {
    pos := ![0, 1]
    cap := ![1, 1]
    sal := ![1, 1]
    cap_nonneg := by intro k; fin_cases k <;> norm_num
    sal_nonneg := by intro k; fin_cases k <;> norm_num
    sal_le_one := by intro k; fin_cases k <;> norm_num
  }
  refine ⟨p, 0, 1, ?_, ?_⟩
  · unfold netSupport Profile.weight
    rw [Fin.sum_univ_two]
    simp [p]
  · unfold netSupport Profile.weight
    rw [Fin.sum_univ_two]
    simp [p]

/--
`T6`: Refined probability of success lies in [0, 1].
Paraphrase: "With absolute values in the denominator, P_ref(i, j) ∈ [0, 1] unconditionally."
-/
theorem probSuccess_mem_Icc {n : ℕ} (p : Profile n) (i j : Fin n) :
    0 ≤ probSuccess p i j ∧ probSuccess p i j ≤ 1 := by
  unfold probSuccess
  set num := ∑ k ∈ Finset.univ.filter (fun k => 0 < netSupport p i j k), netSupport p i j k
  set den := ∑ k : Fin n, |netSupport p i j k|
  have hnum_nonneg : 0 ≤ num :=
    Finset.sum_nonneg (fun k hk => le_of_lt (Finset.mem_filter.mp hk).2)
  have hden_nonneg : 0 ≤ den :=
    Finset.sum_nonneg (fun k _ => abs_nonneg _)
  have hnum_le_den : num ≤ den := by
    calc num
      _ = ∑ k ∈ Finset.univ.filter (fun k => 0 < netSupport p i j k), |netSupport p i j k| := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [abs_of_pos (Finset.mem_filter.mp hk).2]
      _ ≤ ∑ k : Fin n, |netSupport p i j k| :=
          Finset.sum_le_univ_sum_of_nonneg (fun k => abs_nonneg _)
  refine ⟨div_nonneg hnum_nonneg hden_nonneg, ?_⟩
  by_cases hden0 : den = 0
  · rw [hden0, div_zero]; norm_num
  · have hden_pos : 0 < den := lt_of_le_of_ne hden_nonneg (Ne.symm hden0)
    exact (div_le_one hden_pos).mpr hnum_le_den

/--
`T6`: Refined probabilities of success are complementary: P_ref(i, j) + P_ref(j, i) = 1.
Paraphrase: "Moreover, whenever ∑_k |a_k(i, j)| > 0, P_ref(i, j) + P_ref(j, i) = 1."
-/
theorem probSuccess_add_symm {n : ℕ} (p : Profile n) (i j : Fin n)
    (hden : 0 < ∑ k : Fin n, |netSupport p i j k|) :
    probSuccess p i j + probSuccess p j i = 1 := by
  unfold probSuccess
  have hden_eq : (∑ k : Fin n, |netSupport p j i k|) = ∑ k : Fin n, |netSupport p i j k| := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [netSupport_antisymm p j i k, abs_neg]
  rw [hden_eq, ← add_div, div_eq_one_iff_eq (ne_of_gt hden)]
  have h1 :
      ∑ k ∈ Finset.univ.filter (fun k => 0 < netSupport p i j k), netSupport p i j k =
      ∑ k ∈ Finset.univ.filter (fun k => 0 < netSupport p i j k), |netSupport p i j k| :=
    Finset.sum_congr rfl fun k hk => (abs_of_pos (Finset.mem_filter.mp hk).2).symm
  have h2 :
      ∑ k ∈ Finset.univ.filter (fun k => 0 < netSupport p j i k), netSupport p j i k =
      ∑ k ∈ Finset.univ.filter (fun k => ¬ 0 < netSupport p i j k), |netSupport p i j k| := by
    have hsub :
        Finset.univ.filter (fun k : Fin n => 0 < netSupport p j i k) ⊆
        Finset.univ.filter (fun k : Fin n => ¬ 0 < netSupport p i j k) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rw [netSupport_antisymm p j i k] at hk
      linarith
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hpos := (Finset.mem_filter.mp hk).2
      rw [netSupport_antisymm p j i k] at hpos ⊢
      rw [abs_of_neg (by linarith)]
    · intro k hk hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk hnot
      rw [netSupport_antisymm p j i k] at hnot
      have hzero : netSupport p i j k = 0 := by linarith
      simp [hzero]
  rw [h1, h2]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k : Fin n => 0 < netSupport p i j k) (fun k => |netSupport p i j k|)

/--
`D5` (Printed Section 2.5): Probability of status quo without the salience factor S_k.
Paraphrase: "Q_printed(i, j) = ∏_{k ≠ i, k ≠ j} (P_k + (1 - S_k))."
-/
def probStatusQuoPrinted {n : ℕ} (S P : Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∏ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j), (P k + (1 - S k))

/--
`D5` (Refined Section 2.5): Probability of status quo including the salience factor S_k.
Paraphrase: "Q_ref(i, j) = ∏_{k ≠ i, k ≠ j} (S_k P_k + (1 - S_k))."
-/
def probStatusQuo {n : ℕ} (S P : Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∏ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j), (S k * P k + (1 - S k))

/--
`T7` (Counterexample to printed Section 2.5 Q): Q_printed can exceed 1 even when all
S_k, P_k ∈ [0, 1].
Paraphrase: "With three players and third-party values S_2 = 1/2, P_2 = 4/5,
Q_printed(0, 1) = 13/10 > 1."
-/
theorem probStatusQuoPrinted_gt_one_counterexample :
    ∃ (S P : Fin 3 → ℝ),
      (∀ k, 0 ≤ S k ∧ S k ≤ 1) ∧
      (∀ k, 0 ≤ P k ∧ P k ≤ 1) ∧
      1 < probStatusQuoPrinted S P 0 1 := by
  let S : Fin 3 → ℝ := ![1, 1, 1 / 2]
  let P : Fin 3 → ℝ := ![1 / 2, 1 / 2, 4 / 5]
  refine ⟨S, P, ?_, ?_, ?_⟩
  · intro k; fin_cases k <;> norm_num [S]
  · intro k; fin_cases k <;> norm_num [P]
  · unfold probStatusQuoPrinted
    have hfilt : Finset.univ.filter (fun k : Fin 3 => k ≠ 0 ∧ k ≠ 1) = {2} := by
      ext k; fin_cases k <;> simp
    rw [hfilt, Finset.prod_singleton]
    norm_num [S, P]

/--
`T8`: Refined status-quo probability lies in [0, 1].
Paraphrase: "If S_k ∈ [0, 1] and P_k ∈ [0, 1] for every k ∉ {i, j}, then 0 ≤ Q_ref(i, j) ≤ 1."
-/
theorem probStatusQuo_mem_Icc {n : ℕ} (S P : Fin n → ℝ) (i j : Fin n)
    (hS : ∀ k, k ≠ i → k ≠ j → 0 ≤ S k ∧ S k ≤ 1)
    (hP : ∀ k, k ≠ i → k ≠ j → 0 ≤ P k ∧ P k ≤ 1) :
    0 ≤ probStatusQuo S P i j ∧ probStatusQuo S P i j ≤ 1 := by
  unfold probStatusQuo
  have hnonneg : ∀ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j),
      0 ≤ S k * P k + (1 - S k) := fun k hk => by
    have ⟨hi, hj⟩ := (Finset.mem_filter.mp hk).2
    have ⟨hS0, hS1⟩ := hS k hi hj
    have ⟨hP0, _⟩ := hP k hi hj
    nlinarith
  have hle1 : ∀ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j),
      S k * P k + (1 - S k) ≤ 1 := fun k hk => by
    have ⟨hi, hj⟩ := (Finset.mem_filter.mp hk).2
    have ⟨hS0, _⟩ := hS k hi hj
    have ⟨_, hP1⟩ := hP k hi hj
    nlinarith
  refine ⟨Finset.prod_nonneg hnonneg, ?_⟩
  have hprod : ∀ (s : Finset (Fin n)),
      (∀ k ∈ s, 0 ≤ S k * P k + (1 - S k)) →
      (∀ k ∈ s, S k * P k + (1 - S k) ≤ 1) →
      ∏ k ∈ s, (S k * P k + (1 - S k)) ≤ 1 := by
    intro s
    induction s using Finset.cons_induction with
    | empty => intro _ _; simp
    | cons a s ha ih =>
      intro h0 h1
      rw [Finset.prod_cons]
      have ha0 := h0 a (Finset.mem_cons_self a s)
      have ha1 := h1 a (Finset.mem_cons_self a s)
      have hs0 : 0 ≤ ∏ k ∈ s, (S k * P k + (1 - S k)) :=
        Finset.prod_nonneg (fun k hk => h0 k (Finset.mem_cons_of_mem hk))
      have hs1 : ∏ k ∈ s, (S k * P k + (1 - S k)) ≤ 1 :=
        ih (fun k hk => h0 k (Finset.mem_cons_of_mem hk))
           (fun k hk => h1 k (Finset.mem_cons_of_mem hk))
      nlinarith
  exact hprod _ hnonneg hle1

/--
`D6`: Probability of positive change T (Section 2.6).
Paraphrase: "T(x_i, x_j, μ) = 1 if (x_i - x_j)(μ - x_j) > 0 and 0 otherwise."
-/
noncomputable def probPositiveChange (xi xj μ : ℝ) : ℝ :=
  if 0 < (xi - xj) * (μ - xj) then 1 else 0

/-- `T9`: T takes values in {0, 1}. -/
theorem probPositiveChange_zero_or_one (xi xj μ : ℝ) :
    probPositiveChange xi xj μ = 0 ∨ probPositiveChange xi xj μ = 1 := by
  unfold probPositiveChange
  split_ifs <;> simp

/--
`T9`: Characterization of positive change T.
Paraphrase: "Whenever x_j ≠ μ and x_j ≠ x_i, for any step size ε with
0 < ε < min(|μ - x_j|, |x_i - x_j|), shifting x_j by ε toward μ strictly decreases
|x_i - x_j| if and only if T(x_i, x_j, μ) = 1."
-/
theorem probPositiveChange_iff_closer {xi xj μ ε : ℝ}
    (hμ : xj ≠ μ) (hij : xj ≠ xi)
    (hε0 : 0 < ε) (hε1 : ε < |μ - xj|) (hε2 : ε < |xi - xj|) :
    let xj' := if xj < μ then xj + ε else xj - ε
    |xi - xj'| < |xi - xj| ↔ probPositiveChange xi xj μ = 1 := by
  dsimp only
  unfold probPositiveChange
  by_cases hlt : xj < μ
  · simp only [hlt, ↓reduceIte]
    by_cases hxi : xj < xi
    · have hprod : 0 < (xi - xj) * (μ - xj) := mul_pos (by linarith) (by linarith)
      simp only [hprod, ↓reduceIte]
      have habs : |xi - xj| = xi - xj := abs_of_pos (by linarith)
      rw [habs] at hε2 ⊢
      rw [abs_of_pos (by linarith)]
      exact ⟨fun _ => trivial, fun _ => by linarith⟩
    · have hxi_lt : xi < xj := lt_of_le_of_ne (not_lt.mp hxi) (Ne.symm hij)
      have hprod : ¬ 0 < (xi - xj) * (μ - xj) := by nlinarith
      simp only [hprod, ↓reduceIte]
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
      constructor <;> intro h <;> linarith
  · have hgt : μ < xj := lt_of_le_of_ne (not_lt.mp hlt) hμ.symm
    simp only [hlt, ↓reduceIte]
    by_cases hxi : xi < xj
    · have hprod : 0 < (xi - xj) * (μ - xj) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
      simp only [hprod, ↓reduceIte]
      have habs : |xi - xj| = xj - xi := by rw [abs_of_neg (by linarith)]; ring
      rw [habs] at hε2 ⊢
      rw [abs_of_neg (by linarith)]
      exact ⟨fun _ => trivial, fun _ => by linarith⟩
    · have hxi_gt : xj < xi := lt_of_le_of_ne (not_lt.mp hxi) hij
      have hprod : ¬ 0 < (xi - xj) * (μ - xj) := by nlinarith
      simp only [hprod, ↓reduceIte]
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
      constructor <;> intro h <;> linarith

end Bargaining
