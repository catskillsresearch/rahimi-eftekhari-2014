module

public import Mathlib

@[expose] public section

namespace Preana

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
  totalWeightQ ps / 2 ≤ leftWeightQ ps μ ∧ totalWeightQ ps / 2 ≤ rightWeightQ ps μ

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


end Preana
