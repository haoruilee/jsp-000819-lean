module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic

/-!
# JSP-000819 / Erdős Problem #986: Ramsey Number Definitions & Basic Properties

Defines `IsGraphRamsey` and `classicalRamsey` matching `FormalConjectures.ErdosProblems.986`
and `FormalConjectures.Wikipedia.RamseyNumbers`, proves the Erdős–Szekeres upper bound
(so the `sInf` is a genuine minimum over a nonempty set), and provides the witness lemma
`lt_classicalRamsey_of_witness` used by Bradač (2026) (`arXiv:2605.28793`).
-/

@[expose] public section

namespace JSP000819

/-- `IsGraphRamsey n s k` holds iff every simple graph on `Fin n` contains either
an `s`-clique or a `k`-independent set (equivalently a `k`-clique in the complement). -/
def IsGraphRamsey (n s k : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree s ∧ G.IndepSetFree k)

/-- The classical two-color graph Ramsey number `R(s, k)`: the least `n` such that
every simple graph on `n` vertices contains an `s`-clique or a `k`-independent set. -/
noncomputable def classicalRamsey (s k : ℕ) : ℕ :=
  sInf {n : ℕ | IsGraphRamsey n s k}

/-- Equivalence between `G.IndepSetFree k` and `(Gᶜ).CliqueFree k`. -/
lemma indepSetFree_iff_compl_cliqueFree {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    G.IndepSetFree k ↔ (Gᶜ).CliqueFree k := by
  simp only [SimpleGraph.IndepSetFree, SimpleGraph.CliqueFree, SimpleGraph.isNIndepSet_iff,
    SimpleGraph.isNClique_iff]
  refine forall_congr' fun t => not_congr (and_congr_left fun _ => ?_)
  constructor
  · intro h x hx y hy hxy
    exact ⟨hxy, h hx hy hxy⟩
  · intro h x hx y hy hxy
    exact (h hx hy hxy).2

/-- Alternative characterization matching `FormalConjectures.Wikipedia.RamseyNumbers.IsGraphRamsey`. -/
lemma isGraphRamsey_iff_compl (n s k : ℕ) :
    IsGraphRamsey n s k ↔ ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree s ∧ (Gᶜ).CliqueFree k) := by
  simp only [IsGraphRamsey, indepSetFree_iff_compl_cliqueFree]

/-- Monotonicity of `IsGraphRamsey` in the number of vertices `n`. -/
lemma isGraphRamsey_mono {n m s k : ℕ} (hnm : n ≤ m) (h : IsGraphRamsey n s k) :
    IsGraphRamsey m s k := by
  intro G ⟨hG, hI⟩
  let e : Fin n ↪ Fin m := Fin.castLEEmb hnm
  let H : SimpleGraph (Fin n) := G.comap e
  have hHc : H.CliqueFree s := by
    intro t ht
    refine hG (t.map e) ?_
    rw [SimpleGraph.isNClique_iff] at ht ⊢
    refine ⟨?_, by simp [ht.2]⟩
    intro x hx y hy hxy
    rw [Finset.coe_map, Set.mem_image] at hx hy
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun heq => hxy (congrArg e heq)
    exact ht.1 ha hb hab
  have hHi : H.IndepSetFree k := by
    intro t ht
    refine hI (t.map e) ?_
    rw [SimpleGraph.isNIndepSet_iff] at ht ⊢
    refine ⟨?_, by simp [ht.2]⟩
    intro x hx y hy hxy
    rw [Finset.coe_map, Set.mem_image] at hx hy
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun heq => hxy (congrArg e heq)
    exact ht.1 ha hb hab
  exact h H ⟨hHc, hHi⟩

/-- Erdős–Szekeres finiteness lemma: `{n : ℕ | IsGraphRamsey n s k}` is nonempty
for all `s, k : ℕ` (in fact `IsGraphRamsey (Nat.choose (s + k) s) s k`). -/
lemma isGraphRamsey_choose : ∀ N s k : ℕ, s + k = N →
    IsGraphRamsey (Nat.choose (s + k) s) s k := by
  intro N
  induction N with
  | zero =>
    intro s k hsk
    have hs : s = 0 := by omega
    subst hs
    intro G ⟨hG, _⟩
    exact hG ∅ (by simp [SimpleGraph.isNClique_iff])
  | succ N ih =>
    intro s k hsk
    cases s with
    | zero =>
      intro G ⟨hG, _⟩
      exact hG ∅ (by simp [SimpleGraph.isNClique_iff])
    | succ s =>
      cases k with
      | zero =>
        intro G ⟨_, hI⟩
        exact hI ∅ (by simp [SimpleGraph.isNIndepSet_iff])
      | succ k =>
        -- R(s+1, k+1) ≤ R(s, k+1) + R(s+1, k) ≤ C(s+k+1, s) + C(s+k+1, s+1) = C(s+k+2, s+1)
        have h1 : IsGraphRamsey (Nat.choose (s + (k + 1)) s) s (k + 1) := ih s (k + 1) (by omega)
        have h2 : IsGraphRamsey (Nat.choose ((s + 1) + k) (s + 1)) (s + 1) k :=
          ih (s + 1) k (by omega)
        intro G ⟨hG, hI⟩
        have hcard_pos : 0 < Nat.choose ((s + 1) + (k + 1)) (s + 1) :=
          Nat.choose_pos (by omega)
        let v₀ : Fin (Nat.choose ((s + 1) + (k + 1)) (s + 1)) := ⟨0, hcard_pos⟩
        classical
        let A : Finset (Fin (Nat.choose ((s + 1) + (k + 1)) (s + 1))) :=
          (Finset.univ.erase v₀).filter (fun u => G.Adj v₀ u)
        let B : Finset (Fin (Nat.choose ((s + 1) + (k + 1)) (s + 1))) :=
          (Finset.univ.erase v₀).filter (fun u => ¬ G.Adj v₀ u)
        have hAB : A.card + B.card = Nat.choose ((s + 1) + (k + 1)) (s + 1) - 1 := by
          have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ.erase v₀)
            (p := fun u => G.Adj v₀ u)
          simpa [A, B, Finset.card_erase_of_mem (Finset.mem_univ v₀)] using hpart
        have hbinom : Nat.choose ((s + 1) + (k + 1)) (s + 1) =
            Nat.choose (s + (k + 1)) s + Nat.choose ((s + 1) + k) (s + 1) := by
          have hadd : (s + 1) + (k + 1) = (s + k + 1) + 1 := by omega
          have h1' : s + (k + 1) = s + k + 1 := by omega
          have h2' : (s + 1) + k = s + k + 1 := by omega
          rw [hadd, h1', h2', Nat.choose_succ_succ]
        have hcases : Nat.choose (s + (k + 1)) s ≤ A.card ∨
            Nat.choose ((s + 1) + k) (s + 1) ≤ B.card := by
          have hA0 : 1 ≤ Nat.choose (s + (k + 1)) s := Nat.choose_pos (by omega)
          have hB0 : 1 ≤ Nat.choose ((s + 1) + k) (s + 1) := Nat.choose_pos (by omega)
          omega
        rcases hcases with hA | hB
        · -- Extract a Fin-indexed subgraph on A of size C(s + (k+1), s)
          let eA : ↥A ≃ Fin A.card := Fintype.equivFinOfCardEq (show Fintype.card ↥A = A.card by simp)
          let emb : Fin (Nat.choose (s + (k + 1)) s) ↪ Fin (Nat.choose ((s + 1) + (k + 1)) (s + 1)) :=
            (Fin.castLEEmb hA).trans (eA.symm.toEmbedding.trans (Function.Embedding.subtype _))
          let HA : SimpleGraph (Fin (Nat.choose (s + (k + 1)) s)) := G.comap emb
          refine h1 HA ⟨?_, ?_⟩
          · intro t ht
            have hv0_not : v₀ ∉ t.map emb := by
              intro hmem
              rw [Finset.mem_map] at hmem
              rcases hmem with ⟨x, _, hx⟩
              have hmemA : emb x ∈ A := (eA.symm (Fin.castLEEmb hA x)).2
              rw [hx] at hmemA
              have := (Finset.mem_filter.mp hmemA).1
              exact (Finset.mem_erase.mp this).1 rfl
            refine hG (insert v₀ (t.map emb)) ?_
            rw [SimpleGraph.isNClique_iff] at ht ⊢
            refine ⟨?_, ?_⟩
            · intro x hx y hy hxy
              rw [Finset.coe_insert, Set.mem_insert_iff] at hx hy
              rcases hx with rfl | hx <;> rcases hy with rfl | hy
              · exact absurd rfl hxy
              · rw [Finset.coe_map, Set.mem_image] at hy
                rcases hy with ⟨b, _, rfl⟩
                exact (Finset.mem_filter.mp (eA.symm (Fin.castLEEmb hA b)).2).2
              · rw [Finset.coe_map, Set.mem_image] at hx
                rcases hx with ⟨a, _, rfl⟩
                exact (Finset.mem_filter.mp (eA.symm (Fin.castLEEmb hA a)).2).2.symm
              · rw [Finset.coe_map, Set.mem_image] at hx hy
                rcases hx with ⟨a, ha, rfl⟩
                rcases hy with ⟨b, hb, rfl⟩
                exact ht.1 ha hb (fun heq => hxy (congrArg emb heq))
            · rw [Finset.card_insert_of_notMem hv0_not, Finset.card_map, ht.2]
          · intro t ht
            refine hI (t.map emb) ?_
            rw [SimpleGraph.isNIndepSet_iff] at ht ⊢
            refine ⟨?_, by simp [ht.2]⟩
            intro x hx y hy hxy
            rw [Finset.coe_map, Set.mem_image] at hx hy
            rcases hx with ⟨a, ha, rfl⟩
            rcases hy with ⟨b, hb, rfl⟩
            exact ht.1 ha hb (fun heq => hxy (congrArg emb heq))
        · -- Symmetric case on B
          let eB : ↥B ≃ Fin B.card := Fintype.equivFinOfCardEq (show Fintype.card ↥B = B.card by simp)
          let emb : Fin (Nat.choose ((s + 1) + k) (s + 1)) ↪ Fin (Nat.choose ((s + 1) + (k + 1)) (s + 1)) :=
            (Fin.castLEEmb hB).trans (eB.symm.toEmbedding.trans (Function.Embedding.subtype _))
          let HB : SimpleGraph (Fin (Nat.choose ((s + 1) + k) (s + 1))) := G.comap emb
          refine h2 HB ⟨?_, ?_⟩
          · intro t ht
            refine hG (t.map emb) ?_
            rw [SimpleGraph.isNClique_iff] at ht ⊢
            refine ⟨?_, by simp [ht.2]⟩
            intro x hx y hy hxy
            rw [Finset.coe_map, Set.mem_image] at hx hy
            rcases hx with ⟨a, ha, rfl⟩
            rcases hy with ⟨b, hb, rfl⟩
            exact ht.1 ha hb (fun heq => hxy (congrArg emb heq))
          · intro t ht
            have hv0_not : v₀ ∉ t.map emb := by
              intro hmem
              rw [Finset.mem_map] at hmem
              rcases hmem with ⟨x, _, hx⟩
              have hmemB : emb x ∈ B := (eB.symm (Fin.castLEEmb hB x)).2
              rw [hx] at hmemB
              have := (Finset.mem_filter.mp hmemB).1
              exact (Finset.mem_erase.mp this).1 rfl
            refine hI (insert v₀ (t.map emb)) ?_
            rw [SimpleGraph.isNIndepSet_iff] at ht ⊢
            refine ⟨?_, ?_⟩
            · intro x hx y hy hxy
              rw [Finset.coe_insert, Set.mem_insert_iff] at hx hy
              rcases hx with rfl | hx <;> rcases hy with rfl | hy
              · exact absurd rfl hxy
              · rw [Finset.coe_map, Set.mem_image] at hy
                rcases hy with ⟨b, _, rfl⟩
                exact (Finset.mem_filter.mp (eB.symm (Fin.castLEEmb hB b)).2).2
              · rw [Finset.coe_map, Set.mem_image] at hx
                rcases hx with ⟨a, _, rfl⟩
                intro hadj
                exact (Finset.mem_filter.mp (eB.symm (Fin.castLEEmb hB a)).2).2 hadj.symm
              · rw [Finset.coe_map, Set.mem_image] at hx hy
                rcases hx with ⟨a, ha, rfl⟩
                rcases hy with ⟨b, hb, rfl⟩
                exact ht.1 ha hb (fun heq => hxy (congrArg emb heq))
            · rw [Finset.card_insert_of_notMem hv0_not, Finset.card_map, ht.2]

/-- Witness lower bound: if there exists a finite simple graph `G` on `m` vertices that is
both `s`-clique-free and `k`-independent-set-free, then `m < classicalRamsey s k`. -/
theorem lt_classicalRamsey_of_witness {V : Type*} [Fintype V] {m s k : ℕ}
    (G : SimpleGraph V) (hcard : Fintype.card V = m)
    (hG : G.CliqueFree s) (hI : G.IndepSetFree k) :
    m < classicalRamsey s k := by
  have hne : {n : ℕ | IsGraphRamsey n s k}.Nonempty :=
    ⟨Nat.choose (s + k) s, isGraphRamsey_choose (s + k) s k rfl⟩
  have hmem : IsGraphRamsey (classicalRamsey s k) s k := Nat.sInf_mem hne
  by_contra hle
  push Not at hle
  have hm : IsGraphRamsey m s k := isGraphRamsey_mono hle hmem
  let e : V ≃ Fin m := Fintype.equivFinOfCardEq hcard
  let H : SimpleGraph (Fin m) := G.comap e.symm
  refine hm H ⟨?_, ?_⟩
  · intro t ht
    refine hG (t.map e.symm.toEmbedding) ?_
    rw [SimpleGraph.isNClique_iff] at ht ⊢
    refine ⟨?_, by simp [ht.2]⟩
    intro x hx y hy hxy
    rw [Finset.coe_map, Set.mem_image] at hx hy
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    exact ht.1 ha hb (fun heq => hxy (congrArg e.symm heq))
  · intro t ht
    refine hI (t.map e.symm.toEmbedding) ?_
    rw [SimpleGraph.isNIndepSet_iff] at ht ⊢
    refine ⟨?_, by simp [ht.2]⟩
    intro x hx y hy hxy
    rw [Finset.coe_map, Set.mem_image] at hx hy
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    exact ht.1 ha hb (fun heq => hxy (congrArg e.symm heq))

end JSP000819
