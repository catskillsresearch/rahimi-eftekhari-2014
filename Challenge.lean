module

public import Challenge.Basic
public import Challenge.Probabilities
public import Challenge.ExpectedUtility
public import Challenge.RiskLearning
public import Challenge.CaseStudies

/-!
# Palomar challenge: Preana (Eftekhari and Rahimi, Natural Science 2014)

The theorem statements below are the only holes. The definitions, structures, inductives and
the instance that occur in their types are fixed, independently of the solution; each is a
verbatim copy (docstrings included) of the declaration in `Preana/`, kept in the modules
`Challenge/Basic.lean` ... `Challenge/CaseStudies.lean`, which mirror the library modules.
The definitions are concrete, not fillable `definition_names`. Only the theorem proofs are
`sorry` in the Challenge. See `PALOMAR_PREFLIGHT.md`.
-/

@[expose] public section

namespace Preana

theorem Profile.weight_nonneg {n : ℕ} (p : Profile n) (i : Fin n) :
    0 ≤ p.weight i := by
  sorry

theorem Profile.totalWeight_nonneg {n : ℕ} (p : Profile n) :
    0 ≤ p.totalWeight := by
  sorry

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

theorem netSupport_antisymm {n : ℕ} (p : Profile n) (i j k : Fin n) :
    netSupport p i j k = -netSupport p j i k := by
  sorry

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
`T13` (Part 3): Swap symmetry of the six-sector scenario classification.
Paraphrase: "Swapping (e_i, e_j) ↦ (e_j, e_i) swaps iAcquiesces and jAcquiesces while
preserving conflict, stalemate, and compromise."
-/
theorem classifyScenario_swap (ei ej : ℝ) :
    classifyScenario ej ei = (classifyScenario ei ej).swap := by
  sorry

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

/-- `E2`: Total voting weight of Case Study 2 is 677/1000 = 0.677. -/
theorem cs2_totalWeight : totalWeightQ cs2Table3 = 677 / 1000 := by
  sorry

/-- `E2`: Initial weighted median of Case Study 2 is 7 (Belgium, Ireland, Greece). -/
theorem cs2_median_is_seven : isWeightedMedianQ cs2Table3 7 := by
  sorry

/-- `E2`: Repaired Eq. (4) win probability for UK (pos 10) vs Germany (pos 4) is 42/73. -/
theorem cs2_probSuccess_UK_vs_Germany : probSuccessQ cs2Table3 10 4 = 42 / 73 := by
  sorry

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
