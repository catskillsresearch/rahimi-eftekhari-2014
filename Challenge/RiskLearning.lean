module

public import Mathlib

@[expose] public section

namespace Preana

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
  (2 * Sact - Smax - Smin) / (Smax - Smin)

/--
`D12`: Security / risk exponent r_i (Eq. 6).
Paraphrase: "r(R) = (1 - R/3) / (1 + R/3)."
-/
noncomputable def riskFactor (R : ℝ) : ℝ :=
  (1 - R / 3) / (1 + R / 3)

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

/-- Iterated RL risk update over k rounds with constant outcome o (starting from L = 0). -/
def iterateRisk (r β Si : ℝ) (o : OfferOutcome) : ℕ → (ℝ × ℤ)
  | 0 => (r, 0)
  | k + 1 =>
    let (rk, Lk) := iterateRisk r β Si o k
    let L' := updateLearn Lk o
    (updateRisk rk β Si L', L')


end Preana
