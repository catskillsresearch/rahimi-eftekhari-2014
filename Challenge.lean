module

public import Mathlib

/-!
# Palomar challenge: Preana (Eftekhari and Rahimi, Natural Science 2014)

The theorem statements below are the only holes. The definitions, structures, inductives and
the instance that occur in their types are fixed, independently of the solution; each is a
verbatim copy (docstrings included) of the declaration in `Preana/`. The definitions are
concrete, not fillable `definition_names`. Only the theorem proofs are `sorry` in the
Challenge. See `PALOMAR_PREFLIGHT.md`.
-/

@[expose] public section

open scoped BigOperators Classical

namespace Preana


/-!
# Model Input and Median Voter (`Preana/Basic.lean`)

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
    0 ≤ p.weight i := by
  sorry

/-- Total voting weight W = ∑_i c_i * s_i. -/
def Profile.totalWeight {n : ℕ} (p : Profile n) : ℝ :=
  ∑ i : Fin n, p.weight i

theorem Profile.totalWeight_nonneg {n : ℕ} (p : Profile n) :
    0 ≤ p.totalWeight := by
  sorry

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
  sorry

/-- `T1`: Antisymmetry of pairwise votes v^{jm} = -v^{mj}. -/
theorem pairwiseVote_antisymm {n : ℕ} (p : Profile n) (span : ℝ) (j m : Fin n) :
    pairwiseVote p span j m = -pairwiseVote p span m j := by
  sorry

/-- `T1`: Self-vote is zero, v^{jj} = 0. -/
theorem pairwiseVote_self {n : ℕ} (p : Profile n) (span : ℝ) (j : Fin n) :
    pairwiseVote p span j j = 0 := by
  sorry

theorem unnormPairwiseVote_eq_sub_weightedL1 {n : ℕ} (p : Profile n) (y z : ℝ) :
    unnormPairwiseVote p y z = weightedL1 p z - weightedL1 p y := by
  sorry

theorem totalSupport_eq {n : ℕ} (p : Profile n) (span : ℝ) (j : Fin n) :
    totalSupport p span j =
      ((∑ m : Fin n, weightedL1 p (p.pos m)) - (n : ℝ) * weightedL1 p (p.pos j)) / span := by
  sorry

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
  sorry

/--
`T3`: Black's 1D Median Voter Theorem (Condorcet winner).
Paraphrase: "If μ ∈ ℝ is a weighted median of (x, w) with w_k ≥ 0, then μ is a Condorcet
winner: ∑_k w_k (|x_k - y| - |x_k - μ|) ≥ 0 for every y ∈ ℝ."
-/
theorem weightedMedian_isCondorcetWinner {n : ℕ} (p : Profile n) {μ : ℝ}
    (hμ : IsWeightedMedian p μ) : IsCondorcetWinner p μ := by
  sorry

/--
`T3`: Weighted median globally minimizes weighted L¹ distance.
Paraphrase: "μ globally minimizes weighted L¹ distance: ∑_k w_k |x_k - μ| ≤ ∑_k w_k |x_k - y|
for every y ∈ ℝ."
-/
theorem weightedMedian_minimizes_L1 {n : ℕ} (p : Profile n) {μ : ℝ}
    (hμ : IsWeightedMedian p μ) (y : ℝ) :
    weightedL1 p μ ≤ weightedL1 p y := by
  sorry

/--
`T3`: Any player whose position is a weighted median maximizes TotalSupport.
Paraphrase: "Consequently, any player j whose position x_j is a weighted median maximizes
TotalSupport(j) among all players."
-/
theorem weightedMedian_maximizes_totalSupport {n : ℕ} (hn : 0 < n) (p : Profile n)
    {span : ℝ} (hspan : 0 < span) {j : Fin n} (hj : IsWeightedMedian p (p.pos j))
    (m : Fin n) :
    totalSupport p span m ≤ totalSupport p span j := by
  sorry

/--
`T4`: Existence of a weighted median among player positions.
Paraphrase: "For any finite nonempty set of players with nonnegative weights w_k ≥ 0,
there exists a player j whose position x_j is a weighted median."
-/
theorem exists_weightedMedian_player {n : ℕ} (hn : 0 < n) (p : Profile n) :
    ∃ j : Fin n, IsWeightedMedian p (p.pos j) := by
  sorry


/-!
# Transition Probabilities (`Preana/Probabilities.lean`)

Formalizes items `D4`, `T5`, `T6`, `D5`, `T7`, `T8`, `D6`, and `T9` from
`source_paraphrase.md`, including Lean counterexamples to the printed Eq. (4) and
Section 2.5 status-quo probability formulas, together with their repaired versions.
-/

/-- Player k's net support a_k(i, j) = c_k s_k (|x_k - x_j| - |x_k - x_i|) for i over j. -/
def netSupport {n : ℕ} (p : Profile n) (i j k : Fin n) : ℝ :=
  p.weight k * (|p.pos k - p.pos j| - |p.pos k - p.pos i|)

theorem netSupport_antisymm {n : ℕ} (p : Profile n) (i j k : Fin n) :
    netSupport p i j k = -netSupport p j i k := by
  sorry

/--
`D4` (Printed Eq. 4): Probability of success without absolute value in the denominator.
Paraphrase: "P_printed(i, j) = (∑_{k : a_k > 0} a_k) / (∑_k a_k)."
-/
noncomputable def probSuccessPrinted {n : ℕ} (p : Profile n) (i j : Fin n) : ℝ :=
  (∑ k ∈ Finset.univ.filter (fun k => 0 < netSupport p i j k), netSupport p i j k) /
  (∑ k : Fin n, netSupport p i j k)

/--
`D4` (Repaired Eq. 4): Probability of success with absolute values in the denominator.
Paraphrase: "P_rep(i, j) = (∑_{k : a_k > 0} a_k) / (∑_k |a_k|)."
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
  sorry

/--
`T5` (Counterexample 2 to printed Eq. 4): P_printed can be negative.
Paraphrase: "With c = (1, 2), s = (1, 1), x = (0, 1), P_printed(0, 1) = -1 < 0."
-/
theorem probSuccessPrinted_neg_counterexample :
    ∃ (p : Profile 2) (i j : Fin 2), probSuccessPrinted p i j < 0 := by
  sorry

/--
`T5` (Counterexample 3 to printed Eq. 4): Printed denominator vanishes despite nonzero support.
Paraphrase: "With c = (1, 1), s = (1, 1), x = (0, 1), the printed denominator is 0
despite nonzero support."
-/
theorem probSuccessPrinted_zero_denom_counterexample :
    ∃ (p : Profile 2) (i j : Fin 2),
      (0 < ∑ k : Fin 2, |netSupport p i j k|) ∧
      (∑ k : Fin 2, netSupport p i j k) = 0 := by
  sorry

/--
`T6`: Repaired probability of success lies in [0, 1].
Paraphrase: "With absolute values in the denominator, P_rep(i, j) ∈ [0, 1] unconditionally."
-/
theorem probSuccess_mem_Icc {n : ℕ} (p : Profile n) (i j : Fin n) :
    0 ≤ probSuccess p i j ∧ probSuccess p i j ≤ 1 := by
  sorry

/--
`T6`: Repaired probabilities of success are complementary: P_rep(i, j) + P_rep(j, i) = 1.
Paraphrase: "Moreover, whenever ∑_k |a_k(i, j)| > 0, P_rep(i, j) + P_rep(j, i) = 1."
-/
theorem probSuccess_add_symm {n : ℕ} (p : Profile n) (i j : Fin n)
    (hden : 0 < ∑ k : Fin n, |netSupport p i j k|) :
    probSuccess p i j + probSuccess p j i = 1 := by
  sorry

/--
`D5` (Printed Section 2.5): Probability of status quo without the salience factor S_k.
Paraphrase: "Q_printed(i, j) = ∏_{k ≠ i, k ≠ j} (P_k + (1 - S_k))."
-/
def probStatusQuoPrinted {n : ℕ} (S P : Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∏ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j), (P k + (1 - S k))

/--
`D5` (Repaired Section 2.5): Probability of status quo including the salience factor S_k.
Paraphrase: "Q_rep(i, j) = ∏_{k ≠ i, k ≠ j} (S_k P_k + (1 - S_k))."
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
  sorry

/--
`T8`: Repaired status-quo probability lies in [0, 1].
Paraphrase: "If S_k ∈ [0, 1] and P_k ∈ [0, 1] for every k ∉ {i, j}, then 0 ≤ Q_rep(i, j) ≤ 1."
-/
theorem probStatusQuo_mem_Icc {n : ℕ} (S P : Fin n → ℝ) (i j : Fin n)
    (hS : ∀ k, k ≠ i → k ≠ j → 0 ≤ S k ∧ S k ≤ 1)
    (hP : ∀ k, k ≠ i → k ≠ j → 0 ≤ P k ∧ P k ≤ 1) :
    0 ≤ probStatusQuo S P i j ∧ probStatusQuo S P i j ≤ 1 := by
  sorry

/--
`D6`: Probability of positive change T (Section 2.6).
Paraphrase: "T(x_i, x_j, μ) = 1 if (x_i - x_j)(μ - x_j) > 0 and 0 otherwise."
-/
noncomputable def probPositiveChange (xi xj μ : ℝ) : ℝ :=
  if 0 < (xi - xj) * (μ - xj) then 1 else 0

/-- `T9`: T takes values in {0, 1}. -/
theorem probPositiveChange_zero_or_one (xi xj μ : ℝ) :
    probPositiveChange xi xj μ = 0 ∨ probPositiveChange xi xj μ = 1 := by
  sorry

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
  sorry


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
`D8` (Repaired): Dimensionless base for U_bi using the sum (|x_i - μ| + |x_i - x_j|) / Δ.
-/
noncomputable def betterBase (xi xj μ span : ℝ) : ℝ :=
  1 / ((2 : ℕ) : ℝ) - 1 / ((4 : ℕ) : ℝ) * ((|xi - μ| + |xi - xj|) / span)

/-- `D8` (Repaired): Dimensionless base for U_wi using the sum (|x_i - μ| + |x_i - x_j|) / Δ. -/
noncomputable def worseBase (xi xj μ span : ℝ) : ℝ :=
  1 / ((2 : ℕ) : ℝ) + 1 / ((4 : ℕ) : ℝ) * ((|xi - μ| + |xi - xj|) / span)

/-- `D8` (Repaired): Utility of improvement U_bi. -/
noncomputable def utilBetter (xi xj μ span r : ℝ) : ℝ :=
  utilBase (betterBase xi xj μ span) r

/-- `D8` (Repaired): Utility of worsening U_wi. -/
noncomputable def utilWorse (xi xj μ span r : ℝ) : ℝ :=
  utilBase (worseBase xi xj μ span) r

/--
`T10` (Counterexample to printed U_bi base): The printed base can be strictly negative.
Paraphrase: "For x_min = 0, x_max = 4 (Δ = 4), x_i = 0, x_j = 4, μ = 4,
b_printed = -1/2 < 0, making real exponentiation by non-integer r ∈ [1/2, 2] ill-posed."
-/
theorem betterBasePrinted_neg_counterexample :
    betterBasePrinted 0 4 4 4 = -(1 / 2) ∧ betterBasePrinted 0 4 4 4 < 0 := by
  sorry

/-- `T11`: Repaired improvement base lies in [0, 1/2]. -/
theorem betterBase_mem_Icc {xmin xmax xi xj μ : ℝ} (hspan : 0 < xmax - xmin)
    (hi : xmin ≤ xi ∧ xi ≤ xmax) (hj : xmin ≤ xj ∧ xj ≤ xmax) (hμ : xmin ≤ μ ∧ μ ≤ xmax) :
    0 ≤ betterBase xi xj μ (xmax - xmin) ∧ betterBase xi xj μ (xmax - xmin) ≤ 1 / 2 := by
  sorry

/-- `T11`: Repaired worsening base lies in [1/2, 1]. -/
theorem worseBase_mem_Icc {xmin xmax xi xj μ : ℝ} (hspan : 0 < xmax - xmin)
    (hi : xmin ≤ xi ∧ xi ≤ xmax) (hj : xmin ≤ xj ∧ xj ≤ xmax) (hμ : xmin ≤ μ ∧ μ ≤ xmax) :
    1 / 2 ≤ worseBase xi xj μ (xmax - xmin) ∧ worseBase xi xj μ (xmax - xmin) ≤ 1 := by
  sorry

theorem utilBase_anti_b {b₁ b₂ r : ℝ} (hb₁ : 0 ≤ b₁) (h : b₁ ≤ b₂) (hr : 0 < r) :
    utilBase b₂ r ≤ utilBase b₁ r := by
  sorry

theorem utilBase_bounds {b r : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hr : 0 < r) :
    -2 ≤ utilBase b r ∧ utilBase b r ≤ 2 := by
  sorry

/--
`T11`: Ordering and bounds of U_fi, U_sq, U_si.
Paraphrase: "For any r > 0 and d ∈ [0, 1], -2 ≤ U_fi(d, r) ≤ U_sq(r) ≤ U_si(d, r) ≤ 2."
-/
theorem util_ordering {d r : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hr : 0 < r) :
    -2 ≤ utilFail d r ∧ utilFail d r ≤ utilStatusQuo r ∧
    utilStatusQuo r ≤ utilSuccess d r ∧ utilSuccess d r ≤ 2 := by
  sorry

/--
`T11`: Ordering and bounds of repaired U_wi, U_sq, U_bi.
Paraphrase: "-2 ≤ U_wi ≤ U_sq(r) ≤ U_bi ≤ 2."
-/
theorem util_better_worse_ordering {xmin xmax xi xj μ r : ℝ} (hspan : 0 < xmax - xmin)
    (hi : xmin ≤ xi ∧ xi ≤ xmax) (hj : xmin ≤ xj ∧ xj ≤ xmax) (hμ : xmin ≤ μ ∧ μ ≤ xmax)
    (hr : 0 < r) :
    -2 ≤ utilWorse xi xj μ (xmax - xmin) r ∧
    utilWorse xi xj μ (xmax - xmin) r ≤ utilStatusQuo r ∧
    utilStatusQuo r ≤ utilBetter xi xj μ (xmax - xmin) r ∧
    utilBetter xi xj μ (xmax - xmin) r ≤ 2 := by
  sorry

/--
`T12`: Component utility is non-decreasing in the risk/security exponent r > 0.
Paraphrase: "For any base b ∈ [0, 1] and 0 < r_1 ≤ r_2, u(b, r_1) ≤ u(b, r_2)."
-/
theorem utilBase_mono_r {b r₁ r₂ : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hr₁ : 0 < r₁) (h : r₁ ≤ r₂) :
    utilBase b r₁ ≤ utilBase b r₂ := by
  sorry

/-- `T12`: Risk-neutral status quo utility U_sq(1) = 0. -/
theorem utilStatusQuo_one : utilStatusQuo 1 = 0 := by
  sorry

/-- `T12`: Risk-neutral success utility U_si(d, 1) = 2d. -/
theorem utilSuccess_one (d : ℝ) : utilSuccess d 1 = 2 * d := by
  sorry

/-- `T12`: Risk-neutral failure utility U_fi(d, 1) = -2d. -/
theorem utilFail_one (d : ℝ) : utilFail d 1 = -(2 * d) := by
  sorry

/-- `T12`: Risk-neutral zero-sum symmetry U_si(d, 1) + U_fi(d, 1) = 0. -/
theorem utilSuccess_add_utilFail_one (d : ℝ) :
    utilSuccess d 1 + utilFail d 1 = 0 := by
  sorry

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
  sorry

/--
`T13` (Part 2): Expected utility is monotonically non-decreasing in win probability P.
Paraphrase: "If S_j ≥ 0 and U_fi ≤ U_si, then E(U) is non-decreasing in P."
-/
theorem expectedUtility_mono_P {Sj P₁ P₂ Q T Usi Ufi Usq Ubi Uwi : ℝ}
    (hSj : 0 ≤ Sj) (hU : Ufi ≤ Usi) (hP : P₁ ≤ P₂) :
    expectedUtility Sj P₁ Q T Usi Ufi Usq Ubi Uwi ≤
    expectedUtility Sj P₂ Q T Usi Ufi Usq Ubi Uwi := by
  sorry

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

/--
`T13` (Part 3): Swap symmetry of the six-sector scenario classification.
Paraphrase: "Swapping (e_i, e_j) ↦ (e_j, e_i) swaps iAcquiesces and jAcquiesces while
preserving conflict, stalemate, and compromise."
-/
theorem classifyScenario_swap (ei ej : ℝ) :
    classifyScenario ej ei = (classifyScenario ei ej).swap := by
  sorry


/-!
# Risk Normalization and Reinforcement Learning (`Preana/RiskLearning.lean`)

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
  sorry

/-- `T14` (Part 2): Risk factor lies in [1/2, 2] for R ∈ [-1, 1]. -/
theorem riskFactor_mem_Icc {R : ℝ} (h1 : -1 ≤ R) (h2 : R ≤ 1) :
    1 / 2 ≤ riskFactor R ∧ riskFactor R ≤ 2 := by
  sorry

/-- `T14` (Part 2): Exact endpoint and midpoint values of r(R). -/
theorem riskFactor_neg_one : riskFactor (-1) = 2 := by
  sorry

theorem riskFactor_zero : riskFactor 0 = 1 := by
  sorry

theorem riskFactor_one : riskFactor 1 = 1 / 2 := by
  sorry

/--
`T14` (Part 3): Strict antitonicity of r(R) on [-1, 1].
Paraphrase: "r is strictly decreasing on [-1, 1]: -1 ≤ R_1 < R_2 ≤ 1 ⟹ r(R_2) < r(R_1)."
-/
theorem riskFactor_strictAntiOn {R₁ R₂ : ℝ}
    (h1 : -1 ≤ R₁) (h2 : R₂ ≤ 1) (hlt : R₁ < R₂) :
    riskFactor R₂ < riskFactor R₁ := by
  sorry

/--
`T14` (Part 4): Reciprocity r(-R) = (r(R))⁻¹ on [-1, 1].
-/
theorem riskFactor_neg {R : ℝ} (h1 : -1 ≤ R) (h2 : R ≤ 1) :
    riskFactor (-R) = (riskFactor R)⁻¹ := by
  sorry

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
  sorry

/-- `T15` (Part 1): Negative learn entry strictly decreases r when β > 0 and S_i > 0. -/
theorem updateRisk_lt_of_neg {r β Si : ℝ} {L : ℤ}
    (hβ : 0 < β) (hS : 0 < Si) (hL : L < 0) :
    updateRisk r β Si L < r := by
  sorry

/-- `T15` (Part 1): Indifferent player (S_i = 0) does not update r. -/
theorem updateRisk_salience_zero (r β : ℝ) (L : ℤ) :
    updateRisk r β 0 L = r := by
  sorry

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
  sorry

/--
`T15` (Part 2): For any β > 0, S_i > 0, and initial r, sufficiently negative L pushes
updateRisk strictly below 0 (and hence out of [1/2, 2]).
-/
theorem updateRisk_escapes_below_zero {r β Si : ℝ} (hβ : 0 < β) (hS : 0 < Si) :
    ∃ L : ℤ, L < 0 ∧ updateRisk r β Si L < 0 := by
  sorry

/--
`T15` (Part 2): For any β > 0, S_i > 0, and initial r, sufficiently positive L pushes
updateRisk strictly above 2 (out of [1/2, 2]).
-/
theorem updateRisk_escapes_above_two {r β Si : ℝ} (hβ : 0 < β) (hS : 0 < Si) :
    ∃ L : ℤ, 0 < L ∧ 2 < updateRisk r β Si L := by
  sorry


/-!
# Numeric Case Studies (`Preana/CaseStudies.lean`)

Exact rational (`ℚ`) formalization and verification of items `E1`, `E2`, and `E3` from
`source_paraphrase.md`.
-/

/-- Exact rational stakeholder entry (capability, position, salience). -/
structure PlayerQ where
  cap : ℚ
  pos : ℚ
  sal : ℚ
  deriving DecidableEq, Repr

/-- Effective voting weight c * s of a player. -/
def PlayerQ.weight (p : PlayerQ) : ℚ :=
  p.cap * p.sal

/-- Total voting weight ∑ c_k * s_k of a list of players. -/
def totalWeightQ (ps : List PlayerQ) : ℚ :=
  (ps.map PlayerQ.weight).sum

/-- Left cumulative weight ∑_{x_k ≤ μ} w_k. -/
def leftWeightQ (ps : List PlayerQ) (μ : ℚ) : ℚ :=
  ((ps.filter (fun p => decide (p.pos ≤ μ))).map PlayerQ.weight).sum

/-- Right cumulative weight ∑_{x_k ≥ μ} w_k. -/
def rightWeightQ (ps : List PlayerQ) (μ : ℚ) : ℚ :=
  ((ps.filter (fun p => decide (μ ≤ p.pos))).map PlayerQ.weight).sum

/-- Weighted median predicate on a rational player list. -/
def isWeightedMedianQ (ps : List PlayerQ) (μ : ℚ) : Prop :=
  totalWeightQ ps / ((2 : ℕ) : ℚ) ≤ leftWeightQ ps μ ∧ totalWeightQ ps / ((2 : ℕ) : ℚ) ≤ rightWeightQ ps μ

instance (ps : List PlayerQ) (μ : ℚ) : Decidable (isWeightedMedianQ ps μ) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Repaired Eq. (4) probability of success P_rep(x_i, x_j) on a rational player list. -/
def probSuccessQ (ps : List PlayerQ) (xi xj : ℚ) : ℚ :=
  let nets := ps.map (fun p => p.weight * (|p.pos - xj| - |p.pos - xi|))
  ((nets.filter (fun a => decide (0 < a))).sum) / ((nets.map abs).sum)

/-! ## E1. Case Study 1: Oil Floor Price (Tables 1 and 2, 17 Players) -/

/--
`E1`: 17-player oil floor price input from Table 1.
Index 5 is MILITARY (14.10 in Table 1); index 9 is BUSINESS (13.75).
-/
def cs1Table1 : List PlayerQ :=
  [ ⟨65/100, 1425/100, 80/100⟩, -- HAWKS
    ⟨85/100, 1420/100, 85/100⟩, -- IRAN
    ⟨55/100, 1420/100, 65/100⟩, -- RUSSIA
    ⟨70/100, 1410/100, 75/100⟩, -- IPEC
    ⟨50/100, 1410/100, 75/100⟩, -- GULF
    ⟨75/100, 1410/100, 75/100⟩, -- MILITARY (Table 1: 14.10)
    ⟨65/100, 1400/100, 90/100⟩, -- KUWAIT
    ⟨85/100, 1395/100, 85/100⟩, -- TRIBALS
    ⟨95/100, 1390/100, 90/100⟩, -- RELIGIOUS LEADERS
    ⟨60/100, 1375/100, 80/100⟩, -- BUSINESS
    ⟨95/100, 1340/100, 95/100⟩, -- SULTAN
    ⟨45/100, 1335/100, 75/100⟩, -- MAJLIS
    ⟨1,      1325/100, 90/100⟩, -- ABDULLAH
    ⟨105/100, 1300/100, 90/100⟩, -- FAHD
    ⟨60/100, 1300/100, 70/100⟩, -- USA
    ⟨80/100, 1290/100, 85/100⟩, -- NAZER
    ⟨75/100, 1285/100, 75/100⟩  -- EUR/JPN
  ]

/-- `E1`: Table 2 variant where MILITARY (index 5) has initial position 14.00 instead of 14.10. -/
def cs1Table2 : List PlayerQ :=
  cs1Table1.set 5 ⟨75/100, 1400/100, 75/100⟩

/-- `E1`: Total voting weight of Case Study 1 is 4181/400 = 10.4525. -/
theorem cs1_totalWeight : totalWeightQ cs1Table1 = 4181 / 400 := by
  sorry

/--
`E1`: Initial weighted median of Case Study 1 (Table 1) is BUSINESS at 13.75 (55/4),
matching Table 2's reported initial Median Voter.
-/
theorem cs1_median_is_business : isWeightedMedianQ cs1Table1 (55 / 4) := by
  sorry

/-- `E1`: Under the Table 2 variant (MILITARY = 14.00), BUSINESS at 13.75 remains the median. -/
theorem cs1_table2_median_is_business : isWeightedMedianQ cs1Table2 (55 / 4) := by
  sorry

/-- `E1`: Table 1 vs Table 2 input discrepancy on MILITARY (14.10 vs 14.00). -/
theorem cs1_military_discrepancy :
    (cs1Table1[5]'(by decide)).pos = 141 / 10 ∧
    (cs1Table2[5]'(by decide)).pos = 14 ∧
    (cs1Table1[5]'(by decide)).pos ≠ (cs1Table2[5]'(by decide)).pos := by
  sorry

/-! ## E2. Case Study 2: EU Automobile Emission Standards Delay (Table 3, 10 Players) -/

/--
`E2`: 10-player automobile emission standards dataset from Table 3.
Order: Netherlands, Belgium, Luxembourg, Germany, France, Italy, UK, Ireland, Denmark, Greece.
-/
def cs2Table3 : List PlayerQ :=
  [ ⟨8/100,  4,  80/100⟩, -- Netherlands
    ⟨8/100,  7,  40/100⟩, -- Belgium
    ⟨3/100,  4,  20/100⟩, -- Luxembourg
    ⟨16/100, 4,  80/100⟩, -- Germany
    ⟨16/100, 10, 60/100⟩, -- France
    ⟨16/100, 10, 60/100⟩, -- Italy
    ⟨16/100, 10, 90/100⟩, -- UK
    ⟨5/100,  7,  10/100⟩, -- Ireland
    ⟨5/100,  4,  1⟩,      -- Denmark
    ⟨8/100,  7,  70/100⟩  -- Greece
  ]

/-- `E2`: Total voting weight of Case Study 2 is 677/1000 = 0.677. -/
theorem cs2_totalWeight : totalWeightQ cs2Table3 = 677 / 1000 := by
  sorry

/-- `E2`: Initial weighted median of Case Study 2 is 7 (Belgium, Ireland, Greece). -/
theorem cs2_median_is_seven : isWeightedMedianQ cs2Table3 7 := by
  sorry

/-- `E2`: Repaired Eq. (4) win probability for UK (pos 10) vs Germany (pos 4) is 42/73. -/
theorem cs2_probSuccess_UK_vs_Germany : probSuccessQ cs2Table3 10 4 = 42 / 73 := by
  sorry

/-! ## E3. Case Study 3: Iran 2013 Presidential Election (Table 4, 8 Players) -/

/--
`E3`: 8-candidate Iran 2013 presidential election dataset from Table 4.
Order: Jalili, Haddad, Gharazi, Rezayi, Ghalibaf, Velayati, Ruhani, Aref.
-/
def cs3Table4 : List PlayerQ :=
  [ ⟨24/100, 1,  70/100⟩, -- Jalili
    ⟨8/100,  2,  1⟩,      -- Haddad
    ⟨1/100,  4,  1⟩,      -- Gharazi
    ⟨20/100, 4,  60/100⟩, -- Rezayi
    ⟨64/100, 5,  1⟩,      -- Ghalibaf
    ⟨7/100,  5,  25/100⟩, -- Velayati
    ⟨21/100, 8,  1⟩,      -- Ruhani
    ⟨30/100, 10, 70/100⟩  -- Aref
  ]

/-- `E3`: Total voting weight of Case Study 3 is 2911/2000 = 1.4555. -/
theorem cs3_totalWeight : totalWeightQ cs3Table4 = 2911 / 2000 := by
  sorry

/--
`E3`: Initial weighted median of Case Study 3 is 5 (Ghalibaf and Velayati),
matching Round 1 of Figure 13.
-/
theorem cs3_median_is_five : isWeightedMedianQ cs3Table4 5 := by
  sorry

end Preana
