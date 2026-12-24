module
public import Mathlib
@[expose] public section
open scoped BigOperators Classical
namespace Bargaining
structure Profile (n : ℕ) where
  pos : Fin n → ℝ
  cap : Fin n → ℝ
  sal : Fin n → ℝ
  cap_nonneg : ∀ i, 0 ≤ cap i
  sal_nonneg : ∀ i, 0 ≤ sal i
  sal_le_one : ∀ i, sal i ≤ 1
def Profile.weight {n : ℕ} (p : Profile n) (i : Fin n) : ℝ :=
  p.cap i * p.sal i
theorem Profile.weight_nonneg {n : ℕ} (p : Profile n) (i : Fin n) :
    0 ≤ p.weight i := by
  sorry
def Profile.totalWeight {n : ℕ} (p : Profile n) : ℝ :=
  ∑ i : Fin n, p.weight i
theorem Profile.totalWeight_nonneg {n : ℕ} (p : Profile n) :
    0 ≤ p.totalWeight := by
  sorry
def weightedL1 {n : ℕ} (p : Profile n) (y : ℝ) : ℝ :=
  ∑ k : Fin n, p.weight k * |p.pos k - y|
def unnormPairwiseVote {n : ℕ} (p : Profile n) (y z : ℝ) : ℝ :=
  ∑ k : Fin n, p.weight k * (|p.pos k - z| - |p.pos k - y|)
noncomputable def pairwiseVote {n : ℕ} (p : Profile n) (span : ℝ) (j m : Fin n) : ℝ :=
  unnormPairwiseVote p (p.pos j) (p.pos m) / span
noncomputable def totalSupport {n : ℕ} (p : Profile n) (span : ℝ) (j : Fin n) : ℝ :=
  ∑ m : Fin n, pairwiseVote p span j m
def IsWeightedMedian {n : ℕ} (p : Profile n) (μ : ℝ) : Prop :=
  (∑ k ∈ Finset.univ.filter (fun k => p.pos k ≤ μ), p.weight k) ≥ p.totalWeight / ((2 : ℕ) : ℝ) ∧
  (∑ k ∈ Finset.univ.filter (fun k => μ ≤ p.pos k), p.weight k) ≥ p.totalWeight / ((2 : ℕ) : ℝ)
def IsCondorcetWinner {n : ℕ} (p : Profile n) (μ : ℝ) : Prop :=
  ∀ y : ℝ, 0 ≤ unnormPairwiseVote p μ y
theorem unnormPairwiseVote_antisymm {n : ℕ} (p : Profile n) (y z : ℝ) :
    unnormPairwiseVote p y z = -unnormPairwiseVote p z y := by
  sorry
theorem pairwiseVote_antisymm {n : ℕ} (p : Profile n) (span : ℝ) (j m : Fin n) :
    pairwiseVote p span j m = -pairwiseVote p span m j := by
  sorry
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
theorem totalSupport_le_iff_weightedL1_ge {n : ℕ} (hn : 0 < n) (p : Profile n)
    {span : ℝ} (hspan : 0 < span) (j₁ j₂ : Fin n) :
    totalSupport p span j₁ ≤ totalSupport p span j₂ ↔
      weightedL1 p (p.pos j₂) ≤ weightedL1 p (p.pos j₁) := by
  sorry
theorem weightedMedian_isCondorcetWinner {n : ℕ} (p : Profile n) {μ : ℝ}
    (hμ : IsWeightedMedian p μ) : IsCondorcetWinner p μ := by
  sorry
theorem weightedMedian_minimizes_L1 {n : ℕ} (p : Profile n) {μ : ℝ}
    (hμ : IsWeightedMedian p μ) (y : ℝ) :
    weightedL1 p μ ≤ weightedL1 p y := by
  sorry
theorem weightedMedian_maximizes_totalSupport {n : ℕ} (hn : 0 < n) (p : Profile n)
    {span : ℝ} (hspan : 0 < span) {j : Fin n} (hj : IsWeightedMedian p (p.pos j))
    (m : Fin n) :
    totalSupport p span m ≤ totalSupport p span j := by
  sorry
theorem exists_weightedMedian_player {n : ℕ} (hn : 0 < n) (p : Profile n) :
    ∃ j : Fin n, IsWeightedMedian p (p.pos j) := by
  sorry
def netSupport {n : ℕ} (p : Profile n) (i j k : Fin n) : ℝ :=
  p.weight k * (|p.pos k - p.pos j| - |p.pos k - p.pos i|)
theorem netSupport_antisymm {n : ℕ} (p : Profile n) (i j k : Fin n) :
    netSupport p i j k = -netSupport p j i k := by
  sorry
noncomputable def probSuccessPrinted {n : ℕ} (p : Profile n) (i j : Fin n) : ℝ :=
  (∑ k ∈ Finset.univ.filter (fun k => 0 < netSupport p i j k), netSupport p i j k) /
  (∑ k : Fin n, netSupport p i j k)
noncomputable def probSuccess {n : ℕ} (p : Profile n) (i j : Fin n) : ℝ :=
  (∑ k ∈ Finset.univ.filter (fun k => 0 < netSupport p i j k), netSupport p i j k) /
  (∑ k : Fin n, |netSupport p i j k|)
theorem probSuccessPrinted_gt_one_counterexample :
    ∃ (p : Profile 2) (i j : Fin 2), 1 < probSuccessPrinted p i j := by
  sorry
theorem probSuccessPrinted_neg_counterexample :
    ∃ (p : Profile 2) (i j : Fin 2), probSuccessPrinted p i j < 0 := by
  sorry
theorem probSuccessPrinted_zero_denom_counterexample :
    ∃ (p : Profile 2) (i j : Fin 2),
      (0 < ∑ k : Fin 2, |netSupport p i j k|) ∧
      (∑ k : Fin 2, netSupport p i j k) = 0 := by
  sorry
theorem probSuccess_mem_Icc {n : ℕ} (p : Profile n) (i j : Fin n) :
    0 ≤ probSuccess p i j ∧ probSuccess p i j ≤ 1 := by
  sorry
theorem probSuccess_add_symm {n : ℕ} (p : Profile n) (i j : Fin n)
    (hden : 0 < ∑ k : Fin n, |netSupport p i j k|) :
    probSuccess p i j + probSuccess p j i = 1 := by
  sorry
def probStatusQuoPrinted {n : ℕ} (S P : Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∏ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j), (P k + (1 - S k))
def probStatusQuo {n : ℕ} (S P : Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∏ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j), (S k * P k + (1 - S k))
theorem probStatusQuoPrinted_gt_one_counterexample :
    ∃ (S P : Fin 3 → ℝ),
      (∀ k, 0 ≤ S k ∧ S k ≤ 1) ∧
      (∀ k, 0 ≤ P k ∧ P k ≤ 1) ∧
      1 < probStatusQuoPrinted S P 0 1 := by
  sorry
theorem probStatusQuo_mem_Icc {n : ℕ} (S P : Fin n → ℝ) (i j : Fin n)
    (hS : ∀ k, k ≠ i → k ≠ j → 0 ≤ S k ∧ S k ≤ 1)
    (hP : ∀ k, k ≠ i → k ≠ j → 0 ≤ P k ∧ P k ≤ 1) :
    0 ≤ probStatusQuo S P i j ∧ probStatusQuo S P i j ≤ 1 := by
  sorry
noncomputable def probPositiveChange (xi xj μ : ℝ) : ℝ :=
  if 0 < (xi - xj) * (μ - xj) then 1 else 0
theorem probPositiveChange_zero_or_one (xi xj μ : ℝ) :
    probPositiveChange xi xj μ = 0 ∨ probPositiveChange xi xj μ = 1 := by
  sorry
theorem probPositiveChange_iff_closer {xi xj μ ε : ℝ}
    (hμ : xj ≠ μ) (hij : xj ≠ xi)
    (hε0 : 0 < ε) (hε1 : ε < |μ - xj|) (hε2 : ε < |xi - xj|) :
    let xj' := if xj < μ then xj + ε else xj - ε
    |xi - xj'| < |xi - xj| ↔ probPositiveChange xi xj μ = 1 := by
  sorry
noncomputable def utilBase (b r : ℝ) : ℝ :=
  ((2 : ℕ) : ℝ) - ((4 : ℕ) : ℝ) * b ^ r
noncomputable def utilSuccess (d r : ℝ) : ℝ :=
  utilBase (1 / ((2 : ℕ) : ℝ) - 1 / ((2 : ℕ) : ℝ) * d) r
noncomputable def utilFail (d r : ℝ) : ℝ :=
  utilBase (1 / ((2 : ℕ) : ℝ) + 1 / ((2 : ℕ) : ℝ) * d) r
noncomputable def utilStatusQuo (r : ℝ) : ℝ :=
  utilBase (1 / ((2 : ℕ) : ℝ)) r
noncomputable def betterBasePrinted (xi xj μ span : ℝ) : ℝ :=
  1 / ((2 : ℕ) : ℝ) - 1 / ((4 : ℕ) : ℝ) * (|xi - μ| * |xi - xj| / span)
noncomputable def betterBase (xi xj μ span : ℝ) : ℝ :=
  1 / ((2 : ℕ) : ℝ) - 1 / ((4 : ℕ) : ℝ) * ((|xi - μ| + |xi - xj|) / span)
noncomputable def worseBase (xi xj μ span : ℝ) : ℝ :=
  1 / ((2 : ℕ) : ℝ) + 1 / ((4 : ℕ) : ℝ) * ((|xi - μ| + |xi - xj|) / span)
noncomputable def utilBetter (xi xj μ span r : ℝ) : ℝ :=
  utilBase (betterBase xi xj μ span) r
noncomputable def utilWorse (xi xj μ span r : ℝ) : ℝ :=
  utilBase (worseBase xi xj μ span) r
theorem betterBasePrinted_neg_counterexample :
    betterBasePrinted 0 4 4 4 = -(1 / 2) ∧ betterBasePrinted 0 4 4 4 < 0 := by
  sorry
theorem betterBase_mem_Icc {xmin xmax xi xj μ : ℝ} (hspan : 0 < xmax - xmin)
    (hi : xmin ≤ xi ∧ xi ≤ xmax) (hj : xmin ≤ xj ∧ xj ≤ xmax) (hμ : xmin ≤ μ ∧ μ ≤ xmax) :
    0 ≤ betterBase xi xj μ (xmax - xmin) ∧ betterBase xi xj μ (xmax - xmin) ≤ 1 / 2 := by
  sorry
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
theorem util_ordering {d r : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hr : 0 < r) :
    -2 ≤ utilFail d r ∧ utilFail d r ≤ utilStatusQuo r ∧
    utilStatusQuo r ≤ utilSuccess d r ∧ utilSuccess d r ≤ 2 := by
  sorry
theorem util_better_worse_ordering {xmin xmax xi xj μ r : ℝ} (hspan : 0 < xmax - xmin)
    (hi : xmin ≤ xi ∧ xi ≤ xmax) (hj : xmin ≤ xj ∧ xj ≤ xmax) (hμ : xmin ≤ μ ∧ μ ≤ xmax)
    (hr : 0 < r) :
    -2 ≤ utilWorse xi xj μ (xmax - xmin) r ∧
    utilWorse xi xj μ (xmax - xmin) r ≤ utilStatusQuo r ∧
    utilStatusQuo r ≤ utilBetter xi xj μ (xmax - xmin) r ∧
    utilBetter xi xj μ (xmax - xmin) r ≤ 2 := by
  sorry
theorem utilBase_mono_r {b r₁ r₂ : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hr₁ : 0 < r₁) (h : r₁ ≤ r₂) :
    utilBase b r₁ ≤ utilBase b r₂ := by
  sorry
theorem utilStatusQuo_one : utilStatusQuo 1 = 0 := by
  sorry
theorem utilSuccess_one (d : ℝ) : utilSuccess d 1 = 2 * d := by
  sorry
theorem utilFail_one (d : ℝ) : utilFail d 1 = -(2 * d) := by
  sorry
theorem utilSuccess_add_utilFail_one (d : ℝ) :
    utilSuccess d 1 + utilFail d 1 = 0 := by
  sorry
def expectedUtility (Sj P Q T Usi Ufi Usq Ubi Uwi : ℝ) : ℝ :=
  Sj * (P * Usi + (1 - P) * Ufi) + (1 - Sj) * Usi -
  Q * Usq - (1 - Q) * (T * Ubi + (1 - T) * Uwi)
theorem expectedUtility_self_statusQuo (Sj P T r Ubi Uwi : ℝ) :
    expectedUtility Sj P 1 T (utilSuccess 0 r) (utilFail 0 r) (utilStatusQuo r) Ubi Uwi = 0 := by
  sorry
theorem expectedUtility_mono_P {Sj P₁ P₂ Q T Usi Ufi Usq Ubi Uwi : ℝ}
    (hSj : 0 ≤ Sj) (hU : Ufi ≤ Usi) (hP : P₁ ≤ P₂) :
    expectedUtility Sj P₁ Q T Usi Ufi Usq Ubi Uwi ≤
    expectedUtility Sj P₂ Q T Usi Ufi Usq Ubi Uwi := by
  sorry
inductive Scenario where
  | conflict
  | stalemate
  | compromise
  | jAcquiesces
  | iAcquiesces
  deriving DecidableEq, Repr
noncomputable def classifyScenario (ei ej : ℝ) : Scenario :=
  if 0 < ei ∧ 0 < ej then .conflict
  else if ei ≤ 0 ∧ ej ≤ 0 then .stalemate
  else if 0 < ei ∧ ej ≤ 0 then
    if 0 ≤ ei + ej then .compromise else .jAcquiesces
  else
    if 0 ≤ ei + ej then .compromise else .iAcquiesces
def Scenario.swap : Scenario → Scenario
  | .conflict => .conflict
  | .stalemate => .stalemate
  | .compromise => .compromise
  | .jAcquiesces => .iAcquiesces
  | .iAcquiesces => .jAcquiesces
theorem classifyScenario_swap (ei ej : ℝ) :
    classifyScenario ej ei = (classifyScenario ei ej).swap := by
  sorry
noncomputable def riskScore (Sact Smax Smin : ℝ) : ℝ :=
  (((2 : ℕ) : ℝ) * Sact - Smax - Smin) / (Smax - Smin)
noncomputable def riskFactor (R : ℝ) : ℝ :=
  (1 - R / ((3 : ℕ) : ℝ)) / (1 + R / ((3 : ℕ) : ℝ))
theorem riskScore_mem_Icc {Sact Smax Smin : ℝ}
    (hmin : Smin ≤ Sact) (hmax : Sact ≤ Smax) (hlt : Smin < Smax) :
    -1 ≤ riskScore Sact Smax Smin ∧ riskScore Sact Smax Smin ≤ 1 := by
  sorry
theorem riskFactor_mem_Icc {R : ℝ} (h1 : -1 ≤ R) (h2 : R ≤ 1) :
    1 / 2 ≤ riskFactor R ∧ riskFactor R ≤ 2 := by
  sorry
theorem riskFactor_neg_one : riskFactor (-1) = 2 := by
  sorry
theorem riskFactor_zero : riskFactor 0 = 1 := by
  sorry
theorem riskFactor_one : riskFactor 1 = 1 / 2 := by
  sorry
theorem riskFactor_strictAntiOn {R₁ R₂ : ℝ}
    (h1 : -1 ≤ R₁) (h2 : R₂ ≤ 1) (hlt : R₁ < R₂) :
    riskFactor R₂ < riskFactor R₁ := by
  sorry
theorem riskFactor_neg {R : ℝ} (h1 : -1 ≤ R) (h2 : R ≤ 1) :
    riskFactor (-R) = (riskFactor R)⁻¹ := by
  sorry
inductive OfferOutcome where
  | noResponse
  | confrontationILoses
  | compromiseIMovesMore
  | iCapitulates
  | confrontationIWins
  | compromiseJMovesMore
  | jCapitulates
  deriving DecidableEq, Repr
def learnDelta : OfferOutcome → ℤ
  | .noResponse => -1
  | .confrontationILoses => -3
  | .compromiseIMovesMore => -2
  | .iCapitulates => -3
  | .confrontationIWins => 1
  | .compromiseJMovesMore => 2
  | .jCapitulates => 3
def updateLearn (L : ℤ) (o : OfferOutcome) : ℤ :=
  L + learnDelta o
def updateRisk (r β Si : ℝ) (L : ℤ) : ℝ :=
  r + β * Si * (L : ℝ)
theorem updateRisk_gt_of_pos {r β Si : ℝ} {L : ℤ}
    (hβ : 0 < β) (hS : 0 < Si) (hL : 0 < L) :
    r < updateRisk r β Si L := by
  sorry
theorem updateRisk_lt_of_neg {r β Si : ℝ} {L : ℤ}
    (hβ : 0 < β) (hS : 0 < Si) (hL : L < 0) :
    updateRisk r β Si L < r := by
  sorry
theorem updateRisk_salience_zero (r β : ℝ) (L : ℤ) :
    updateRisk r β 0 L = r := by
  sorry
def iterateRisk (r β Si : ℝ) (o : OfferOutcome) : ℕ → (ℝ × ℤ)
  | 0 => (r, 0)
  | k + 1 =>
    let (rk, Lk) := iterateRisk r β Si o k
    let L' := updateLearn Lk o
    (updateRisk rk β Si L', L')
theorem updateRisk_default_escapes_below_half :
    updateRisk (1 / 2) (1 / 100) 1 (-1) = 49 / 100 ∧
    updateRisk (1 / 2) (1 / 100) 1 (-1) < 1 / 2 := by
  sorry
theorem updateRisk_escapes_below_zero {r β Si : ℝ} (hβ : 0 < β) (hS : 0 < Si) :
    ∃ L : ℤ, L < 0 ∧ updateRisk r β Si L < 0 := by
  sorry
theorem updateRisk_escapes_above_two {r β Si : ℝ} (hβ : 0 < β) (hS : 0 < Si) :
    ∃ L : ℤ, 0 < L ∧ 2 < updateRisk r β Si L := by
  sorry
structure PlayerQ where
  cap : ℚ
  pos : ℚ
  sal : ℚ
  deriving DecidableEq, Repr
def PlayerQ.weight (p : PlayerQ) : ℚ :=
  p.cap * p.sal
def totalWeightQ (ps : List PlayerQ) : ℚ :=
  (ps.map PlayerQ.weight).sum
def leftWeightQ (ps : List PlayerQ) (μ : ℚ) : ℚ :=
  ((ps.filter (fun p => decide (p.pos ≤ μ))).map PlayerQ.weight).sum
def rightWeightQ (ps : List PlayerQ) (μ : ℚ) : ℚ :=
  ((ps.filter (fun p => decide (μ ≤ p.pos))).map PlayerQ.weight).sum
def isWeightedMedianQ (ps : List PlayerQ) (μ : ℚ) : Prop :=
  totalWeightQ ps / ((2 : ℕ) : ℚ) ≤ leftWeightQ ps μ ∧ totalWeightQ ps / ((2 : ℕ) : ℚ) ≤ rightWeightQ ps μ
instance (ps : List PlayerQ) (μ : ℚ) : Decidable (isWeightedMedianQ ps μ) :=
  inferInstanceAs (Decidable (_ ∧ _))
def probSuccessQ (ps : List PlayerQ) (xi xj : ℚ) : ℚ :=
  let nets := ps.map (fun p => p.weight * (|p.pos - xj| - |p.pos - xi|))
  ((nets.filter (fun a => decide (0 < a))).sum) / ((nets.map abs).sum)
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
def cs1Table2 : List PlayerQ :=
  cs1Table1.set 5 ⟨75/100, 1400/100, 75/100⟩
theorem cs1_totalWeight : totalWeightQ cs1Table1 = 4181 / 400 := by
  sorry
theorem cs1_median_is_business : isWeightedMedianQ cs1Table1 (55 / 4) := by
  sorry
theorem cs1_table2_median_is_business : isWeightedMedianQ cs1Table2 (55 / 4) := by
  sorry
theorem cs1_military_discrepancy :
    (cs1Table1[5]'(by decide)).pos = 141 / 10 ∧
    (cs1Table2[5]'(by decide)).pos = 14 ∧
    (cs1Table1[5]'(by decide)).pos ≠ (cs1Table2[5]'(by decide)).pos := by
  sorry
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
theorem cs2_totalWeight : totalWeightQ cs2Table3 = 677 / 1000 := by
  sorry
theorem cs2_median_is_seven : isWeightedMedianQ cs2Table3 7 := by
  sorry
theorem cs2_probSuccess_UK_vs_Germany : probSuccessQ cs2Table3 10 4 = 42 / 73 := by
  sorry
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
theorem cs3_totalWeight : totalWeightQ cs3Table4 = 2911 / 2000 := by
  sorry
theorem cs3_median_is_five : isWeightedMedianQ cs3Table4 5 := by
  sorry
noncomputable def absSupportSum {n : ℕ} (p : Profile n) (i j : Fin n) : ℝ :=
  ∑ k : Fin n, |netSupport p i j k|
noncomputable def probSuccessRobust {n : ℕ} (p : Profile n) (i j : Fin n) : ℝ :=
  if absSupportSum p i j = 0 then 1 / ((2 : ℕ) : ℝ) else probSuccess p i j
theorem probSuccessRobust_mem_Icc {n : ℕ} (p : Profile n) (i j : Fin n) :
    0 ≤ probSuccessRobust p i j ∧ probSuccessRobust p i j ≤ 1 := by
  sorry
theorem probSuccessRobust_add_symm {n : ℕ} (p : Profile n) (i j : Fin n) :
    probSuccessRobust p i j + probSuccessRobust p j i = 1 := by
  sorry
noncomputable def pairwiseVoteRobust {n : ℕ} (p : Profile n) (span : ℝ) (j m : Fin n) : ℝ :=
  if 0 < span then unnormPairwiseVote p (p.pos j) (p.pos m) / span
  else unnormPairwiseVote p (p.pos j) (p.pos m)
noncomputable def totalSupportRobust {n : ℕ} (p : Profile n) (span : ℝ) (j : Fin n) : ℝ :=
  ∑ m : Fin n, pairwiseVoteRobust p span j m
theorem weightedMedian_maximizes_totalSupportRobust {n : ℕ} (hn : 0 < n) (p : Profile n)
    (span : ℝ) {j : Fin n} (hj : IsWeightedMedian p (p.pos j)) (m : Fin n) :
    totalSupportRobust p span m ≤ totalSupportRobust p span j := by
  sorry
noncomputable def majorityWeight {n : ℕ} (p : Profile n) (y z : ℝ) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k => |p.pos k - y| < |p.pos k - z|), p.weight k
def WeightedMajorityPref {n : ℕ} (p : Profile n) (μ y : ℝ) : Prop :=
  majorityWeight p y μ ≤ majorityWeight p μ y
def IsWeightedMajorityWinner {n : ℕ} (p : Profile n) (μ : ℝ) : Prop :=
  ∀ y : ℝ, WeightedMajorityPref p μ y
theorem weightedMedian_isWeightedMajorityWinner {n : ℕ} (p : Profile n) {μ : ℝ}
    (hμ : IsWeightedMedian p μ) : IsWeightedMajorityWinner p μ := by
  sorry
def learnAfter (o : OfferOutcome) (k : ℕ) : ℤ :=
  (k : ℤ) * learnDelta o
noncomputable def riskTrajectory (r β Si : ℝ) (o : OfferOutcome) : ℕ → ℝ
  | 0 => r
  | k + 1 => updateRisk (riskTrajectory r β Si o k) β Si (learnAfter o (k + 1))
noncomputable def updateRiskClamped (r β Si : ℝ) (L : ℤ) : ℝ :=
  max (1 / ((2 : ℕ) : ℝ)) (min ((2 : ℕ) : ℝ) (updateRisk r β Si L))
noncomputable def riskTrajectoryClamped (r β Si : ℝ) (o : OfferOutcome) : ℕ → ℝ
  | 0 => r
  | k + 1 => updateRiskClamped (riskTrajectoryClamped r β Si o k) β Si (learnAfter o (k + 1))
theorem riskTrajectory_closed_form (r β Si : ℝ) (o : OfferOutcome) (k : ℕ) :
    riskTrajectory r β Si o k =
      r + β * Si * (learnDelta o : ℝ) * ((k : ℝ) * ((k : ℝ) + 1) / ((2 : ℕ) : ℝ)) := by
  sorry
noncomputable def lossRoundBound (β Si : ℝ) : ℕ :=
  ⌈((2 : ℕ) : ℝ) / (β * Si)⌉₊ + 1
noncomputable def winRoundBound (β Si : ℝ) : ℕ :=
  ⌈1 / (β * Si)⌉₊ + 1
theorem riskTrajectory_loss_below_bound {r β Si : ℝ} (hβ : 0 < β) (hS : 0 < Si)
    (hr : r ≤ 1) (o : OfferOutcome) (ho : learnDelta o = -3) :
    riskTrajectory r β Si o (lossRoundBound β Si) < -1 := by
  sorry
theorem riskTrajectory_win_above_bound {r β Si : ℝ} (hβ : 0 < β) (hS : 0 < Si)
    (hr : -1 ≤ r) (o : OfferOutcome) (ho : learnDelta o = 3) :
    1 < riskTrajectory r β Si o (winRoundBound β Si) := by
  sorry
theorem updateRiskClamped_mem_Icc (r β Si : ℝ) (L : ℤ) :
    1 / ((2 : ℕ) : ℝ) ≤ updateRiskClamped r β Si L ∧
      updateRiskClamped r β Si L ≤ ((2 : ℕ) : ℝ) := by
  sorry
theorem riskTrajectoryClamped_mem_Icc (r β Si : ℝ) (o : OfferOutcome) (k : ℕ) :
    1 / ((2 : ℕ) : ℝ) ≤ riskTrajectoryClamped r β Si o (k + 1) ∧
      riskTrajectoryClamped r β Si o (k + 1) ≤ ((2 : ℕ) : ℝ) := by
  sorry
noncomputable def clampUnit (x : ℝ) : ℝ := max (-1) (min 1 x)
noncomputable def riskScoreRobust (Sact Smax Smin : ℝ) : ℝ :=
  if Smax ≤ Smin then 0 else clampUnit (riskScore Sact Smax Smin)
noncomputable def riskFactorRobust (R : ℝ) : ℝ :=
  riskFactor (clampUnit R)
noncomputable def clampProb (x : ℝ) : ℝ := max 0 (min 1 x)
noncomputable def probStatusQuoRobust {n : ℕ} (S P : Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∏ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j),
    (clampProb (S k) * clampProb (P k) + (1 - clampProb (S k)))
noncomputable def normDistRobust (xi xj span : ℝ) : ℝ :=
  if 0 < span then clampProb (|xi - xj| / span) else 0
noncomputable def utilBaseRobust (b r : ℝ) : ℝ :=
  utilBase (clampProb b) (max (1 / ((2 : ℕ) : ℝ)) (min ((2 : ℕ) : ℝ) r))
noncomputable def utilSuccessRobust (d r : ℝ) : ℝ :=
  utilBaseRobust (1 / ((2 : ℕ) : ℝ) - 1 / ((2 : ℕ) : ℝ) * d) r
noncomputable def utilFailRobust (d r : ℝ) : ℝ :=
  utilBaseRobust (1 / ((2 : ℕ) : ℝ) + 1 / ((2 : ℕ) : ℝ) * d) r
noncomputable def utilStatusQuoRobust (r : ℝ) : ℝ :=
  utilBaseRobust (1 / ((2 : ℕ) : ℝ)) r
noncomputable def betterBaseRobust (xi xj μ span : ℝ) : ℝ :=
  if 0 < span then
    max 0 (min (1 / ((2 : ℕ) : ℝ)) (betterBase xi xj μ span))
  else 1 / ((2 : ℕ) : ℝ)
noncomputable def worseBaseRobust (xi xj μ span : ℝ) : ℝ :=
  if 0 < span then
    max (1 / ((2 : ℕ) : ℝ)) (min 1 (worseBase xi xj μ span))
  else 1 / ((2 : ℕ) : ℝ)
noncomputable def utilBetterRobust (xi xj μ span r : ℝ) : ℝ :=
  utilBaseRobust (betterBaseRobust xi xj μ span) r
noncomputable def utilWorseRobust (xi xj μ span r : ℝ) : ℝ :=
  utilBaseRobust (worseBaseRobust xi xj μ span) r
noncomputable def perceivedExpectedUtility
    (Sj P Q T d rji xi xj μ span : ℝ) : ℝ :=
  expectedUtility Sj P Q T (utilSuccess d rji) (utilFail d rji) (utilStatusQuo rji)
    (utilBetter xi xj μ span rji) (utilWorse xi xj μ span rji)
noncomputable def clampSalience (s : ℝ) : ℝ := clampProb s
noncomputable def clampProbability (x : ℝ) : ℝ := clampProb x
noncomputable def probPositiveChangeRobust (xi xj μ : ℝ) : ℝ :=
  clampProb (probPositiveChange xi xj μ)
noncomputable def expectedUtilityRobust (Sj P Q T Usi Ufi Usq Ubi Uwi : ℝ) : ℝ :=
  expectedUtility (clampSalience Sj) (clampProbability P) (clampProbability Q)
    (clampProbability T) (max (-((2 : ℕ) : ℝ)) (min ((2 : ℕ) : ℝ) Usi))
    (max (-((2 : ℕ) : ℝ)) (min ((2 : ℕ) : ℝ) Ufi))
    (max (-((2 : ℕ) : ℝ)) (min ((2 : ℕ) : ℝ) Usq))
    (max (-((2 : ℕ) : ℝ)) (min ((2 : ℕ) : ℝ) Ubi))
    (max (-((2 : ℕ) : ℝ)) (min ((2 : ℕ) : ℝ) Uwi))
noncomputable def robustPipelineEU {n : ℕ} (p : Profile n) (span : ℝ)
    (S Pext : Fin n → ℝ) (i j : Fin n) (μ r : ℝ) : ℝ :=
  let d := normDistRobust (p.pos i) (p.pos j) span
  expectedUtility (clampSalience (p.sal j)) (probSuccessRobust p i j)
    (probStatusQuoRobust S Pext i j) (probPositiveChange (p.pos i) (p.pos j) μ)
    (utilSuccessRobust d r) (utilFailRobust d r) (utilStatusQuoRobust r)
    (utilBetterRobust (p.pos i) (p.pos j) μ span r)
    (utilWorseRobust (p.pos i) (p.pos j) μ span r)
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
  sorry
theorem robustPipelineEU_bounds {n : ℕ} (p : Profile n) (span : ℝ)
    (S Pext : Fin n → ℝ) (i j : Fin n) (μ r : ℝ) :
    -((4 : ℕ) : ℝ) ≤ robustPipelineEU p span S Pext i j μ r ∧
      robustPipelineEU p span S Pext i j μ r ≤ ((4 : ℕ) : ℝ) := by
  sorry
def emptyProfile : Profile 0 where
  pos := Fin.elim0
  cap := Fin.elim0
  sal := Fin.elim0
  cap_nonneg := fun i => i.elim0
  sal_nonneg := fun i => i.elim0
  sal_le_one := fun i => i.elim0
noncomputable def perceivedExpectedUtilityRobust {n : ℕ} (p : Profile n) (span : ℝ)
    (S Pext : Fin n → ℝ) (i j : Fin n) (μ Rji : ℝ) : ℝ :=
  let d := normDistRobust (p.pos i) (p.pos j) span
  let r := riskFactorRobust Rji
  expectedUtility (clampSalience (p.sal j)) (probSuccessRobust p i j)
    (probStatusQuoRobust S Pext i j) (probPositiveChange (p.pos i) (p.pos j) μ)
    (utilSuccessRobust d r) (utilFailRobust d r) (utilStatusQuoRobust r)
    (utilBetterRobust (p.pos i) (p.pos j) μ span r)
    (utilWorseRobust (p.pos i) (p.pos j) μ span r)
theorem perceivedExpectedUtilityRobust_bounds {n : ℕ} (p : Profile n) (span : ℝ)
    (S Pext : Fin n → ℝ) (i j : Fin n) (μ Rji : ℝ) :
    -((4 : ℕ) : ℝ) ≤ perceivedExpectedUtilityRobust p span S Pext i j μ Rji ∧
      perceivedExpectedUtilityRobust p span S Pext i j μ Rji ≤ ((4 : ℕ) : ℝ) := by
  sorry
noncomputable def learnRobust (L : ℤ) : ℝ := max (-1) (min 1 (L : ℝ))
noncomputable def updateRiskRobust (r β Si : ℝ) (L : ℤ) : ℝ :=
  max (1 / ((2 : ℕ) : ℝ)) (min ((2 : ℕ) : ℝ) (r + β * Si * learnRobust L))
theorem updateRiskRobust_mem_Icc (r β Si : ℝ) (L : ℤ) :
    1 / ((2 : ℕ) : ℝ) ≤ updateRiskRobust r β Si L ∧
      updateRiskRobust r β Si L ≤ ((2 : ℕ) : ℝ) := by
  sorry
noncomputable def riskTrajectoryRobust (r β Si : ℝ) (o : OfferOutcome) : ℕ → ℝ
  | 0 => r
  | k + 1 => updateRiskRobust (riskTrajectoryRobust r β Si o k) β Si (learnAfter o (k + 1))
theorem riskTrajectoryRobust_mem_Icc (r β Si : ℝ) (o : OfferOutcome) (k : ℕ) :
    1 / ((2 : ℕ) : ℝ) ≤ riskTrajectoryRobust r β Si o (k + 1) ∧
      riskTrajectoryRobust r β Si o (k + 1) ≤ ((2 : ℕ) : ℝ) := by
  sorry
noncomputable def playerEU {n : ℕ} (p : Profile n) (span μ Q r P : ℝ) (i j : Fin n) : ℝ :=
  let d := |p.pos i - p.pos j| / span
  expectedUtility (p.sal j) P Q (probPositiveChange (p.pos i) (p.pos j) μ)
    (utilSuccess d r) (utilFail d r) (utilStatusQuo r)
    (utilBetter (p.pos i) (p.pos j) μ span r)
    (utilWorse (p.pos i) (p.pos j) μ span r)
noncomputable def offerScenario {n : ℕ} (p : Profile n) (span μ Qi Qj ri rj Pij Pji : ℝ)
    (i j : Fin n) : Scenario :=
  classifyScenario (playerEU p span μ Qi ri Pij i j) (playerEU p span μ Qj rj Pji j i)
noncomputable def offerScenarioPrinted {n : ℕ} (p : Profile n) (span μ Qi Qj ri rj : ℝ)
    (i j : Fin n) : Scenario :=
  offerScenario p span μ Qi Qj ri rj (probSuccessPrinted p i j) (probSuccessPrinted p j i) i j
noncomputable def offerScenarioRefined {n : ℕ} (p : Profile n) (span μ Qi Qj ri rj : ℝ)
    (i j : Fin n) : Scenario :=
  offerScenario p span μ Qi Qj ri rj (probSuccess p i j) (probSuccess p j i) i j
noncomputable def euProbThreshold (Sj Q T Usi Ufi Usq Ubi Uwi : ℝ) : ℝ :=
  -(expectedUtility Sj 0 Q T Usi Ufi Usq Ubi Uwi) / (Sj * (Usi - Ufi))
theorem classifyScenario_ne_of_sign_flip {ei₁ ei₂ ej : ℝ}
    (h : (0 < ei₁ ∧ ei₂ ≤ 0) ∨ (ei₁ ≤ 0 ∧ 0 < ei₂)) :
    classifyScenario ei₁ ej ≠ classifyScenario ei₂ ej := by
  sorry
theorem expectedUtility_pos_iff_gt_threshold {Sj P Q T Usi Ufi Usq Ubi Uwi : ℝ}
    (hSj : 0 < Sj) (hU : Ufi < Usi) :
    0 < expectedUtility Sj P Q T Usi Ufi Usq Ubi Uwi ↔
      euProbThreshold Sj Q T Usi Ufi Usq Ubi Uwi < P := by
  sorry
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
  sorry
theorem probSuccessPrinted_out_of_unit_of_mixed_support {n : ℕ} (p : Profile n) (i j : Fin n)
    (hneg : 0 < ∑ k ∈ Finset.univ.filter (fun k => netSupport p i j k < 0), (-netSupport p i j k))
    (hgt : (∑ k ∈ Finset.univ.filter (fun k => netSupport p i j k < 0), (-netSupport p i j k)) <
      ∑ k ∈ Finset.univ.filter (fun k => 0 < netSupport p i j k), netSupport p i j k) :
    1 < probSuccessPrinted p i j ∧ probSuccessPrinted p j i < 0 ∧
      1 / ((2 : ℕ) : ℝ) < probSuccess p i j ∧ probSuccess p i j < 1 := by
  sorry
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
theorem cs2_belgium_france_scenario_flip :
    probSuccessPrinted cs2Profile 1 4 = ((341 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) ∧
    probSuccess cs2Profile 1 4 = ((341 : ℕ) : ℝ) / ((677 : ℕ) : ℝ) ∧
    offerScenarioPrinted cs2Profile ((6 : ℕ) : ℝ) ((7 : ℕ) : ℝ) 1 1 1 1 1 4 = Scenario.compromise ∧
    offerScenarioRefined cs2Profile ((6 : ℕ) : ℝ) ((7 : ℕ) : ℝ) 1 1 1 1 1 4 = Scenario.conflict ∧
    offerScenarioPrinted cs2Profile ((6 : ℕ) : ℝ) ((7 : ℕ) : ℝ) 1 1 1 1 1 4 ≠
      offerScenarioRefined cs2Profile ((6 : ℕ) : ℝ) ((7 : ℕ) : ℝ) 1 1 1 1 1 4 := by
  sorry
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
theorem cs3_ghalibaf_jalili_scenario_flip :
    probSuccess cs3Profile 4 0 = ((2285 : ℕ) : ℝ) / ((2701 : ℕ) : ℝ) ∧
    offerScenarioPrinted cs3Profile ((9 : ℕ) : ℝ) ((5 : ℕ) : ℝ) 1 1 1 1 4 0 = Scenario.jAcquiesces ∧
    offerScenarioRefined cs3Profile ((9 : ℕ) : ℝ) ((5 : ℕ) : ℝ) 1 1 1 1 4 0 = Scenario.compromise ∧
    offerScenarioPrinted cs3Profile ((9 : ℕ) : ℝ) ((5 : ℕ) : ℝ) 1 1 1 1 4 0 ≠
      offerScenarioRefined cs3Profile ((9 : ℕ) : ℝ) ((5 : ℕ) : ℝ) 1 1 1 1 4 0 := by
  sorry
def netSupportPos {n : ℕ} (p : Profile n) (xi xj : ℝ) (k : Fin n) : ℝ :=
  p.weight k * (|p.pos k - xj| - |p.pos k - xi|)
noncomputable def absSupportSumPos {n : ℕ} (p : Profile n) (xi xj : ℝ) : ℝ :=
  ∑ k : Fin n, |netSupportPos p xi xj k|
noncomputable def probSuccessPosRobust {n : ℕ} (p : Profile n) (xi xj : ℝ) : ℝ :=
  if absSupportSumPos p xi xj = 0 then 1 / ((2 : ℕ) : ℝ)
  else (∑ k ∈ Finset.univ.filter (fun k => 0 < netSupportPos p xi xj k),
    netSupportPos p xi xj k) / absSupportSumPos p xi xj
theorem probSuccessPosRobust_eq_probSuccessRobust {n : ℕ} (p : Profile n) (i j : Fin n) :
    probSuccessPosRobust p (p.pos i) (p.pos j) = probSuccessRobust p i j := by
  sorry
theorem probSuccessPosRobust_emptyProfile (xi xj : ℝ) :
    probSuccessPosRobust emptyProfile xi xj = 1 / ((2 : ℕ) : ℝ) := by
  sorry
theorem emptyProfile_totalWeight_and_median (μ : ℝ) :
    emptyProfile.totalWeight = 0 ∧ IsWeightedMedian emptyProfile μ := by
  sorry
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
  sorry
theorem unnormPairwiseVote_eq_of_no_interior {n : ℕ} (p : Profile n) {y z : ℝ}
    (hyz : y < z) (hno : ∀ k : Fin n, y < p.pos k → p.pos k < z → p.weight k = 0) :
    unnormPairwiseVote p y z = (z - y) * (majorityWeight p y z - majorityWeight p z y) := by
  sorry
theorem aggregateDistance_iff_weightedMajority_of_no_interior {n : ℕ} (p : Profile n) {y z : ℝ}
    (hyz : y < z) (hno : ∀ k : Fin n, y < p.pos k → p.pos k < z → p.weight k = 0) :
    0 ≤ unnormPairwiseVote p y z ↔ WeightedMajorityPref p y z := by
  sorry
theorem exists_left_interior_voter_of_divergence {n : ℕ} (p : Profile n) {y z : ℝ}
    (hyz : y < z) (hmaj : WeightedMajorityPref p y z) (hdist : unnormPairwiseVote p y z < 0) :
    ∃ k : Fin n, 0 < p.weight k ∧ y < p.pos k ∧ p.pos k < (y + z) / ((2 : ℕ) : ℝ) := by
  sorry
theorem exists_right_interior_voter_of_divergence {n : ℕ} (p : Profile n) {y z : ℝ}
    (hyz : y < z) (hmaj : WeightedMajorityPref p z y) (hdist : 0 < unnormPairwiseVote p y z) :
    ∃ k : Fin n, 0 < p.weight k ∧ (y + z) / ((2 : ℕ) : ℝ) < p.pos k ∧ p.pos k < z := by
  sorry
theorem exists_interior_voter_of_divergence {n : ℕ} (p : Profile n) {y z : ℝ}
    (hyz : y < z) (hdis : ¬ (0 ≤ unnormPairwiseVote p y z ↔ WeightedMajorityPref p y z)) :
    ∃ k : Fin n, 0 < p.weight k ∧ y < p.pos k ∧ p.pos k < z := by
  sorry
theorem weightedMedian_shared_winner {n : ℕ} (p : Profile n) {μ : ℝ}
    (hμ : IsWeightedMedian p μ) :
    IsCondorcetWinner p μ ∧ IsWeightedMajorityWinner p μ := by
  sorry
noncomputable def probSuccessMajority {n : ℕ} (p : Profile n) (i j : Fin n) : ℝ :=
  let denom := majorityWeight p (p.pos i) (p.pos j) + majorityWeight p (p.pos j) (p.pos i)
  if denom = 0 then 1 / ((2 : ℕ) : ℝ)
  else majorityWeight p (p.pos i) (p.pos j) / denom
noncomputable def offerScenarioMajority {n : ℕ} (p : Profile n) (span μ Qi Qj ri rj : ℝ)
    (i j : Fin n) : Scenario :=
  offerScenario p span μ Qi Qj ri rj (probSuccessMajority p i j) (probSuccessMajority p j i) i j
noncomputable def divergenceProfile3 : Profile 3 where
  pos := ![0, ((4 : ℕ) : ℝ), ((10 : ℕ) : ℝ)]
  cap := ![((10 : ℕ) : ℝ) / ((7 : ℕ) : ℝ), ((2 : ℕ) : ℝ), ((2 : ℕ) : ℝ)]
  sal := ![((7 : ℕ) : ℝ) / ((10 : ℕ) : ℝ), 1, 1]
  cap_nonneg := by intro i; fin_cases i <;> norm_num
  sal_nonneg := by intro i; fin_cases i <;> norm_num
  sal_le_one := by intro i; fin_cases i <;> norm_num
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
  sorry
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
  sorry
noncomputable def endogenousEU (Sj P d r : ℝ) : ℝ :=
  expectedUtility Sj P 1 0 (utilSuccess d r) (utilFail d r) (utilStatusQuo r) 0 0
theorem endogenousEU_pos_of_r_mem_Ioc {Sj P d r : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1) (hSj0 : 0 ≤ Sj) (hSj1 : Sj ≤ 1)
    (hP : 1 / ((2 : ℕ) : ℝ) < P) (hP1 : P ≤ 1) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    0 < endogenousEU Sj P d r := by
  sorry
theorem endogenousEU_neg_of_r_neg {Sj P d r : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1) (hSj0 : 0 ≤ Sj) (hSj1 : Sj ≤ 1)
    (hP : 1 / ((2 : ℕ) : ℝ) < P) (hP1 : P ≤ 1) (hr : r < 0) :
    endogenousEU Sj P d r < 0 := by
  sorry
noncomputable def bargainingStep (Sj P d β Si : ℝ) (o : OfferOutcome) (st : ℝ × ℤ) : ℝ × ℤ :=
  if 0 < endogenousEU Sj P d st.1 then
    let L' := updateLearn st.2 o
    (updateRisk st.1 β Si L', L')
  else st
noncomputable def bargainingStepClamped (Sj P d β Si : ℝ) (o : OfferOutcome) (st : ℝ × ℤ) : ℝ × ℤ :=
  if 0 < endogenousEU Sj P d st.1 then
    let L' := updateLearn st.2 o
    (updateRiskClamped st.1 β Si L', L')
  else st
noncomputable def bargainingRun (Sj P d β Si r₀ : ℝ) (o : OfferOutcome) (k : ℕ) : ℝ × ℤ :=
  Nat.rec (motive := fun _ => ℝ × ℤ) (r₀, 0) (fun _ st => bargainingStep Sj P d β Si o st) k
noncomputable def bargainingRunClamped (Sj P d β Si r₀ : ℝ) (o : OfferOutcome) (k : ℕ) : ℝ × ℤ :=
  Nat.rec (motive := fun _ => ℝ × ℤ) (r₀, 0) (fun _ st => bargainingStepClamped Sj P d β Si o st) k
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
  sorry
theorem bargainingRun_exists_nonpos {Sj P d β Si r₀ : ℝ} {o : OfferOutcome}
    (hd0 : 0 < d) (hd1 : d < 1) (hSj0 : 0 ≤ Sj) (hSj1 : Sj ≤ 1)
    (hP : 1 / ((2 : ℕ) : ℝ) < P) (hP1 : P ≤ 1) (hβ : 0 < β) (hS : 0 < Si)
    (hrlo : 1 / ((2 : ℕ) : ℝ) ≤ r₀) (hrhi : r₀ ≤ 1)
    (ho : learnDelta o < 0) :
    ∃ k : ℕ, (bargainingRun Sj P d β Si r₀ o k).1 ≤ 0 := by
  sorry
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
  sorry
end Bargaining
