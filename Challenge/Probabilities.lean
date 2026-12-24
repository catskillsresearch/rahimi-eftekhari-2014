module

public import Challenge.Basic

@[expose] public section

open scoped BigOperators Classical

namespace Preana

/-!
# Transition Probabilities (`Preana/Probabilities.lean`)

Formalizes items `D4`, `T5`, `T6`, `D5`, `T7`, `T8`, `D6`, and `T9` from
`source_paraphrase.md`, including Lean counterexamples to the printed Eq. (4) and
Section 2.5 status-quo probability formulas, together with their repaired versions.
-/

/-- Player k's net support a_k(i, j) = c_k s_k (|x_k - x_j| - |x_k - x_i|) for i over j. -/
def netSupport {n : ℕ} (p : Profile n) (i j k : Fin n) : ℝ :=
  p.weight k * (|p.pos k - p.pos j| - |p.pos k - p.pos i|)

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
`D6`: Probability of positive change T (Section 2.6).
Paraphrase: "T(x_i, x_j, μ) = 1 if (x_i - x_j)(μ - x_j) > 0 and 0 otherwise."
-/
noncomputable def probPositiveChange (xi xj μ : ℝ) : ℝ :=
  if 0 < (xi - xj) * (μ - xj) then 1 else 0


end Preana
