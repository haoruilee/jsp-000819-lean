module

public import JSP000819

/-!
# Semantic Bridge & Independent Audit Entry Point for JSP-000819 (Erdős #986)

Verifies that:
1. `JSP000819.IsGraphRamsey` is definitionally equivalent to the complement-clique formulation
   used in `FormalConjectures.Wikipedia.RamseyNumbers.IsGraphRamsey`.
2. `JSP000819.classicalRamsey` equals `sInf {n : ℕ | IsGraphRamsey n s k}`, matching
   `FormalConjectures.ErdosProblems.986` (`SimpleGraph.classicalRamsey`), and the set is
   always nonempty by Erdős–Szekeres (`JSP000819.isGraphRamsey_choose`).
3. `JSP000819.bradac_2026_theorem` (explicit exponent `c = 2s - 4`) and `JSP000819.erdos_986`
   have the exact expected types with zero `sorry` and standard axioms only.
-/

@[expose] public section

namespace JSP000819.Verification

/-- Complement-clique Ramsey property matching `FormalConjectures.Wikipedia.RamseyNumbers`. -/
def fcIsGraphRamsey (n s k : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree s ∧ (Gᶜ).CliqueFree k)

/-- Exact equivalence between `JSP000819.IsGraphRamsey` and `fcIsGraphRamsey`. -/
theorem isGraphRamsey_bridge (n s k : ℕ) :
    JSP000819.IsGraphRamsey n s k ↔ fcIsGraphRamsey n s k :=
  JSP000819.isGraphRamsey_iff_compl n s k

/-- Exact equality of the classical Ramsey number under both formulations. -/
theorem classicalRamsey_bridge (s k : ℕ) :
    JSP000819.classicalRamsey s k = sInf {n : ℕ | fcIsGraphRamsey n s k} := by
  unfold JSP000819.classicalRamsey
  congr 1
  ext n
  exact isGraphRamsey_bridge n s k

/-- Non-vacuity: the Ramsey set `{n | fcIsGraphRamsey n s k}` is always nonempty. -/
theorem ramseySet_nonempty (s k : ℕ) : {n : ℕ | fcIsGraphRamsey n s k}.Nonempty :=
  ⟨Nat.choose (s + k) s, (isGraphRamsey_bridge _ _ _).mp (JSP000819.isGraphRamsey_choose _ _ _ rfl)⟩

/-- Main theorem restated directly in terms of `sInf {n | fcIsGraphRamsey n s k}`:
matches `FormalConjectures.ErdosProblems.986.erdos_986` verbatim. -/
theorem erdos_986_semantic_bridge :
    ∀ (s : ℕ), 3 ≤ s →
      ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧
        ∀ᶠ (k : ℕ) in Filter.atTop,
          ((sInf {n : ℕ | fcIsGraphRamsey n s k} : ℕ) : ℝ) ≥
            C * (k : ℝ) ^ (s - 1) / (Real.log (k : ℝ)) ^ c := by
  intro s hs
  obtain ⟨c, C, hc, hC, hev⟩ := JSP000819.erdos_986 s hs
  refine ⟨c, C, hc, hC, ?_⟩
  filter_upwards [hev] with k hk
  rwa [← classicalRamsey_bridge s k]

/-- Explicit Bradač (2026) exponent `c = 2s - 4` restated in the complement-clique formulation. -/
theorem bradac_2026_semantic_bridge (s : ℕ) (hs : 3 ≤ s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ (k : ℕ) in Filter.atTop,
        ((sInf {n : ℕ | fcIsGraphRamsey n s k} : ℕ) : ℝ) ≥
          C * (k : ℝ) ^ (s - 1) / (Real.log (k : ℝ)) ^ ((2 * s - 4 : ℕ) : ℝ) := by
  obtain ⟨C, hC, hev⟩ := JSP000819.bradac_2026_theorem s hs
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev] with k hk
  rwa [← classicalRamsey_bridge s k]

end JSP000819.Verification
