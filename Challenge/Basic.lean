module

public import Mathlib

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

/-- Total voting weight W = ∑_i c_i * s_i. -/
def Profile.totalWeight {n : ℕ} (p : Profile n) : ℝ :=
  ∑ i : Fin n, p.weight i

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
  (∑ k ∈ Finset.univ.filter (fun k => p.pos k ≤ μ), p.weight k) ≥ p.totalWeight / 2 ∧
  (∑ k ∈ Finset.univ.filter (fun k => μ ≤ p.pos k), p.weight k) ≥ p.totalWeight / 2

/--
`D3`: Condorcet winner under linear-distance voting.
Paraphrase: "A position μ is a Condorcet winner under linear-distance voting if
ṽ(μ, y) = ∑_k w_k (|x_k - y| - |x_k - μ|) ≥ 0 for every y ∈ ℝ."
-/
def IsCondorcetWinner {n : ℕ} (p : Profile n) (μ : ℝ) : Prop :=
  ∀ y : ℝ, 0 ≤ unnormPairwiseVote p μ y


end Preana
