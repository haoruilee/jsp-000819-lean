module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# Advertised Statements for JSP-000819 (Erdős Problem #986, Bradač 2026)

Pure-Mathlib statement surface for Palomar / Comparator verification:
1. `JSP000819Palomar.ramseySet_nonempty` — finiteness/non-vacuity by Erdős–Szekeres.
2. `JSP000819Palomar.erdos_986` — `∀ s ≥ 3, ∃ c > 0, ∃ C > 0, ∀ᶠ k, R(s, k) ≥ C k^{s-1} / (log k)^c`.
3. `JSP000819Palomar.bradac_2026_theorem` — explicit exponent `c = 2s - 4`.
-/

@[expose] public section

namespace JSP000819Palomar

/-- Complement-clique Ramsey property matching `FormalConjectures.Wikipedia.RamseyNumbers`. -/
def fcIsGraphRamsey (n s k : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree s ∧ (Gᶜ).CliqueFree k)

theorem ramseySet_nonempty (s k : ℕ) : {n : ℕ | fcIsGraphRamsey n s k}.Nonempty := by
  sorry

theorem erdos_986 :
    ∀ (s : ℕ), 3 ≤ s →
      ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧
        ∀ᶠ (k : ℕ) in Filter.atTop,
          ((sInf {n : ℕ | fcIsGraphRamsey n s k} : ℕ) : ℝ) ≥
            C * (k : ℝ) ^ (s - 1) / (Real.log (k : ℝ)) ^ c := by
  sorry

theorem bradac_2026_theorem (s : ℕ) (hs : 3 ≤ s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ (k : ℕ) in Filter.atTop,
        ((sInf {n : ℕ | fcIsGraphRamsey n s k} : ℕ) : ℝ) ≥
          C * (k : ℝ) ^ (s - 1) / (Real.log (k : ℝ)) ^ ((2 * s - 4 : ℕ) : ℝ) := by
  sorry

end JSP000819Palomar
