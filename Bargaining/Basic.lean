module

public import Mathlib

@[expose] public section

open scoped BigOperators Classical

namespace Bargaining

/-!
# Model Input and Median Voter (`Bargaining/Basic.lean`)

Formalizes items `D1`, `D2`, `D3`, and `T1`–`T4` from `source_paraphrase.md`.
-/

/--
`D1`: Stakeholder game profile.
Paraphrase: "A stakeholder profile with n players consists of three real-valued vectors:
ideal positions x_i ∈ ℝ on a one-dimensional continuum, capabilities c_i ≥ 0, and
issue saliences s_i ∈ [0, 1]."
-/
structure Profile (n : ℕ) where
  pos : Fin n → ℝ
  cap : Fin n → ℝ
  sal : Fin n → ℝ
  cap_nonneg : ∀ i, 0 ≤ cap i
  sal_nonneg : ∀ i, 0 ≤ sal i
  sal_le_one : ∀ i, sal i ≤ 1

/-- Effective voting weight w_i = c_i * s_i of player i. -/
def Profile.weight {n : ℕ} (p : Profile n) (i : Fin n) : ℝ :=
  p.cap i * p.sal i

theorem Profile.weight_nonneg {n : ℕ} (p : Profile n) (i : Fin n) :
    0 ≤ p.weight i :=
  mul_nonneg (p.cap_nonneg i) (p.sal_nonneg i)

/-- Total voting weight W = ∑_i c_i * s_i. -/
def Profile.totalWeight {n : ℕ} (p : Profile n) : ℝ :=
  ∑ i : Fin n, p.weight i

theorem Profile.totalWeight_nonneg {n : ℕ} (p : Profile n) :
    0 ≤ p.totalWeight :=
  Finset.sum_nonneg (fun i _ => p.weight_nonneg i)

/-- Weighted L¹ distance ∑_k w_k * |x_k - y| from a candidate position y. -/
def weightedL1 {n : ℕ} (p : Profile n) (y : ℝ) : ℝ :=
  ∑ k : Fin n, p.weight k * |p.pos k - y|

/-- Unnormalized pairwise vote ∑_k w_k * (|x_k - z| - |x_k - y|) for y over z. -/
def unnormPairwiseVote {n : ℕ} (p : Profile n) (y z : ℝ) : ℝ :=
  ∑ k : Fin n, p.weight k * (|p.pos k - z| - |p.pos k - y|)

/--
`D2`: Pairwise vote v^{jm} (Eq. 1).
Paraphrase: "Player k's pairwise support for position x_j over position x_m is
c_k s_k (|x_k - x_m| - |x_k - x_j|) / Δ, and the aggregate pairwise vote is v^{jm} = ∑_k v_k^{jm}."
-/
noncomputable def pairwiseVote {n : ℕ} (p : Profile n) (span : ℝ) (j m : Fin n) : ℝ :=
  unnormPairwiseVote p (p.pos j) (p.pos m) / span

/--
`D2`: Total support of player j across all opponents.
Paraphrase: "Player j's total support across all opponents is TotalSupport(j) = ∑_m v^{jm}."
-/
noncomputable def totalSupport {n : ℕ} (p : Profile n) (span : ℝ) (j : Fin n) : ℝ :=
  ∑ m : Fin n, pairwiseVote p span j m

/--
`D3`: Weighted median position.
Paraphrase: "A real number μ ∈ ℝ is a weighted median of positions x_0, ..., x_{n-1} with
nonnegative weights w_0, ..., w_{n-1} if ∑_{k : x_k ≤ μ} w_k ≥ W/2 and
∑_{k : x_k ≥ μ} w_k ≥ W/2."
-/
def IsWeightedMedian {n : ℕ} (p : Profile n) (μ : ℝ) : Prop :=
  (∑ k ∈ Finset.univ.filter (fun k => p.pos k ≤ μ), p.weight k) ≥ p.totalWeight / ((2 : ℕ) : ℝ) ∧
  (∑ k ∈ Finset.univ.filter (fun k => μ ≤ p.pos k), p.weight k) ≥ p.totalWeight / ((2 : ℕ) : ℝ)

/--
`D3`: Condorcet winner under linear-distance voting.
Paraphrase: "A position μ is a Condorcet winner under linear-distance voting if
ṽ(μ, y) = ∑_k w_k (|x_k - y| - |x_k - μ|) ≥ 0 for every y ∈ ℝ."
-/
def IsCondorcetWinner {n : ℕ} (p : Profile n) (μ : ℝ) : Prop :=
  ∀ y : ℝ, 0 ≤ unnormPairwiseVote p μ y

/--
`T1`: Antisymmetry of unnormalized pairwise votes.
Paraphrase: "For any positions y, z, ṽ(y, z) = -ṽ(z, y)."
-/
theorem unnormPairwiseVote_antisymm {n : ℕ} (p : Profile n) (y z : ℝ) :
    unnormPairwiseVote p y z = -unnormPairwiseVote p z y := by
  unfold unnormPairwiseVote
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- `T1`: Antisymmetry of pairwise votes v^{jm} = -v^{mj}. -/
theorem pairwiseVote_antisymm {n : ℕ} (p : Profile n) (span : ℝ) (j m : Fin n) :
    pairwiseVote p span j m = -pairwiseVote p span m j := by
  unfold pairwiseVote
  rw [unnormPairwiseVote_antisymm, neg_div]

/-- `T1`: Self-vote is zero, v^{jj} = 0. -/
theorem pairwiseVote_self {n : ℕ} (p : Profile n) (span : ℝ) (j : Fin n) :
    pairwiseVote p span j j = 0 := by
  unfold pairwiseVote unnormPairwiseVote
  simp

theorem unnormPairwiseVote_eq_sub_weightedL1 {n : ℕ} (p : Profile n) (y z : ℝ) :
    unnormPairwiseVote p y z = weightedL1 p z - weightedL1 p y := by
  unfold unnormPairwiseVote weightedL1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem totalSupport_eq {n : ℕ} (p : Profile n) (span : ℝ) (j : Fin n) :
    totalSupport p span j =
      ((∑ m : Fin n, weightedL1 p (p.pos m)) - (n : ℝ) * weightedL1 p (p.pos j)) / span := by
  unfold totalSupport pairwiseVote
  rw [← Finset.sum_div]
  congr 1
  simp_rw [unnormPairwiseVote_eq_sub_weightedL1]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/--
`T2`: Equivalence of total support maximization and weighted L¹ minimization.
Paraphrase: "For a profile with n ≥ 1 players and Δ > 0, player j maximizes TotalSupport(j)
if and only if x_j minimizes the weighted L¹ distance L₁(y) = ∑_k w_k |x_k - y| over players'
positions."
-/
theorem totalSupport_le_iff_weightedL1_ge {n : ℕ} (hn : 0 < n) (p : Profile n)
    {span : ℝ} (hspan : 0 < span) (j₁ j₂ : Fin n) :
    totalSupport p span j₁ ≤ totalSupport p span j₂ ↔
      weightedL1 p (p.pos j₂) ≤ weightedL1 p (p.pos j₁) := by
  rw [totalSupport_eq, totalSupport_eq, div_le_div_iff_of_pos_right hspan]
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/--
`T3`: Black's 1D Median Voter Theorem (Condorcet winner).
Paraphrase: "If μ ∈ ℝ is a weighted median of (x, w) with w_k ≥ 0, then μ is a Condorcet
winner: ∑_k w_k (|x_k - y| - |x_k - μ|) ≥ 0 for every y ∈ ℝ."
-/
theorem weightedMedian_isCondorcetWinner {n : ℕ} (p : Profile n) {μ : ℝ}
    (hμ : IsWeightedMedian p μ) : IsCondorcetWinner p μ := by
  intro y
  rcases lt_trichotomy y μ with hlt | rfl | hgt
  · -- Case y < μ: split into {μ ≤ pos k} and {pos k < μ}
    unfold unnormPairwiseVote
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => μ ≤ p.pos k)]
    have h1 :
        ∑ k ∈ Finset.univ.filter (fun k => μ ≤ p.pos k),
          p.weight k * (|p.pos k - y| - |p.pos k - μ|) =
        (μ - y) * ∑ k ∈ Finset.univ.filter (fun k => μ ≤ p.pos k), p.weight k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkx : μ ≤ p.pos k := (Finset.mem_filter.mp hk).2
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      ring
    have h2 :
        -(μ - y) * ∑ k ∈ Finset.univ.filter (fun k => ¬ μ ≤ p.pos k), p.weight k ≤
        ∑ k ∈ Finset.univ.filter (fun k => ¬ μ ≤ p.pos k),
          p.weight k * (|p.pos k - y| - |p.pos k - μ|) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have htri : |p.pos k - μ| ≤ |p.pos k - y| + |y - μ| := abs_sub_le (p.pos k) y μ
      have habs : |y - μ| = μ - y := by rw [abs_of_neg (by linarith)]; ring
      have hdiff : -(μ - y) ≤ |p.pos k - y| - |p.pos k - μ| := by linarith
      have hw := p.weight_nonneg k
      nlinarith
    have hsplit :
        (∑ k ∈ Finset.univ.filter (fun k => μ ≤ p.pos k), p.weight k) +
        (∑ k ∈ Finset.univ.filter (fun k => ¬ μ ≤ p.pos k), p.weight k) = p.totalWeight := by
      exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => μ ≤ p.pos k) p.weight
    have hmed : p.totalWeight / 2 ≤ ∑ k ∈ Finset.univ.filter (fun k => μ ≤ p.pos k), p.weight k :=
      hμ.2
    nlinarith
  · -- Case y = μ
    unfold unnormPairwiseVote
    simp
  · -- Case μ < y: split into {pos k ≤ μ} and {μ < pos k}
    unfold unnormPairwiseVote
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => p.pos k ≤ μ)]
    have h1 :
        ∑ k ∈ Finset.univ.filter (fun k => p.pos k ≤ μ),
          p.weight k * (|p.pos k - y| - |p.pos k - μ|) =
        (y - μ) * ∑ k ∈ Finset.univ.filter (fun k => p.pos k ≤ μ), p.weight k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkx : p.pos k ≤ μ := (Finset.mem_filter.mp hk).2
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      ring
    have h2 :
        -(y - μ) * ∑ k ∈ Finset.univ.filter (fun k => ¬ p.pos k ≤ μ), p.weight k ≤
        ∑ k ∈ Finset.univ.filter (fun k => ¬ p.pos k ≤ μ),
          p.weight k * (|p.pos k - y| - |p.pos k - μ|) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have htri : |p.pos k - μ| ≤ |p.pos k - y| + |y - μ| := abs_sub_le (p.pos k) y μ
      have habs : |y - μ| = y - μ := abs_of_pos (by linarith)
      have hdiff : -(y - μ) ≤ |p.pos k - y| - |p.pos k - μ| := by linarith
      have hw := p.weight_nonneg k
      nlinarith
    have hsplit :
        (∑ k ∈ Finset.univ.filter (fun k => p.pos k ≤ μ), p.weight k) +
        (∑ k ∈ Finset.univ.filter (fun k => ¬ p.pos k ≤ μ), p.weight k) = p.totalWeight := by
      exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => p.pos k ≤ μ) p.weight
    have hmed : p.totalWeight / 2 ≤ ∑ k ∈ Finset.univ.filter (fun k => p.pos k ≤ μ), p.weight k :=
      hμ.1
    nlinarith

/--
`T3`: Weighted median globally minimizes weighted L¹ distance.
Paraphrase: "μ globally minimizes weighted L¹ distance: ∑_k w_k |x_k - μ| ≤ ∑_k w_k |x_k - y|
for every y ∈ ℝ."
-/
theorem weightedMedian_minimizes_L1 {n : ℕ} (p : Profile n) {μ : ℝ}
    (hμ : IsWeightedMedian p μ) (y : ℝ) :
    weightedL1 p μ ≤ weightedL1 p y := by
  have h := weightedMedian_isCondorcetWinner p hμ y
  rw [unnormPairwiseVote_eq_sub_weightedL1] at h
  linarith

/--
`T3`: Any player whose position is a weighted median maximizes TotalSupport.
Paraphrase: "Consequently, any player j whose position x_j is a weighted median maximizes
TotalSupport(j) among all players."
-/
theorem weightedMedian_maximizes_totalSupport {n : ℕ} (hn : 0 < n) (p : Profile n)
    {span : ℝ} (hspan : 0 < span) {j : Fin n} (hj : IsWeightedMedian p (p.pos j))
    (m : Fin n) :
    totalSupport p span m ≤ totalSupport p span j := by
  rw [totalSupport_le_iff_weightedL1_ge hn p hspan]
  exact weightedMedian_minimizes_L1 p hj (p.pos m)

/--
`T4`: Existence of a weighted median among player positions.
Paraphrase: "For any finite nonempty set of players with nonnegative weights w_k ≥ 0,
there exists a player j whose position x_j is a weighted median."
-/
theorem exists_weightedMedian_player {n : ℕ} (hn : 0 < n) (p : Profile n) :
    ∃ j : Fin n, IsWeightedMedian p (p.pos j) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let S : Finset (Fin n) :=
    Finset.univ.filter (fun j =>
      p.totalWeight / 2 ≤ ∑ k ∈ Finset.univ.filter (fun k => p.pos k ≤ p.pos j), p.weight k)
  have hS_ne : S.Nonempty := by
    obtain ⟨jmax, _, hjmax⟩ := Finset.exists_max_image Finset.univ p.pos Finset.univ_nonempty
    refine ⟨jmax, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hfilt : Finset.univ.filter (fun k : Fin n => p.pos k ≤ p.pos jmax) = Finset.univ := by
      ext k
      simp [hjmax k (Finset.mem_univ k)]
    rw [hfilt]
    have hw := p.totalWeight_nonneg
    unfold Profile.totalWeight at hw ⊢
    linarith
  obtain ⟨j0, hj0S, hj0min⟩ := Finset.exists_min_image S p.pos hS_ne
  refine ⟨j0, (Finset.mem_filter.mp hj0S).2, ?_⟩
  let L : Finset (Fin n) := Finset.univ.filter (fun k => p.pos k < p.pos j0)
  have hsplit :
      (∑ k ∈ Finset.univ.filter (fun k => p.pos j0 ≤ p.pos k), p.weight k) +
      (∑ k ∈ Finset.univ.filter (fun k => ¬ p.pos j0 ≤ p.pos k), p.weight k) = p.totalWeight :=
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => p.pos j0 ≤ p.pos k) p.weight
  have hLeq : Finset.univ.filter (fun k : Fin n => ¬ p.pos j0 ≤ p.pos k) = L := by
    ext k
    simp [L, not_le]
  rw [hLeq] at hsplit
  by_cases hL : L.Nonempty
  · obtain ⟨kmax, hkmaxL, hkmax⟩ := Finset.exists_max_image L p.pos hL
    have hkmax_not_S : kmax ∉ S := by
      intro hmem
      have h1 := hj0min kmax hmem
      have h2 := (Finset.mem_filter.mp hkmaxL).2
      linarith
    have hlt : ∑ k ∈ Finset.univ.filter (fun k => p.pos k ≤ p.pos kmax), p.weight k <
        p.totalWeight / 2 := by
      by_contra hge
      push Not at hge
      exact hkmax_not_S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
    have hL_eq : L = Finset.univ.filter (fun k => p.pos k ≤ p.pos kmax) := by
      ext k
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hk
        exact hkmax k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
      · intro hk
        have hkm := (Finset.mem_filter.mp hkmaxL).2
        linarith
    rw [hL_eq] at hsplit
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hL
    rw [hL, Finset.sum_empty, add_zero] at hsplit
    have hw := p.totalWeight_nonneg
    linarith

end Bargaining
