module

public import JSP000819.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic

/-!
# JSP-000819 / Erdős Problem #986: Probabilistic & Counting Lemmas

Formalizes the three probabilistic/counting lemmas from Bradač (2026) (`arXiv:2605.28793`)
using pure finite `Finset` averaging (no measure theory):
- `exists_cliqueFree_of_T_free` (Lemma 2.2, `lem:Ts-free-Ks-free`): passing from a
  transitive-tournament-free binary relation to a `K_s`-free simple graph via a random ordering.
- `ramsey_lower_of_indep_count` (Lemma 2.3, `lem:sampling-Ks-free`): random vertex sampling
  plus deletion yielding a lower bound on `classicalRamsey s k`.
- `tuple_tree_counting` (Lemma 2.6, `lem:tree-counting`): counting leaves of a prefix-closed
  tuple tree with bounded degree, marked-child degree, and unmarked-step count.
-/

@[expose] public section

namespace JSP000819

/-- A binary relation `R` on `V` is `T_s`-free if there is no injective `s`-tuple
whose forward pairs are all related by `R`. -/
def IsTransitiveTournamentFree {V : Type*} (R : V → V → Prop) (s : ℕ) : Prop :=
  ¬ ∃ f : Fin s → V, Function.Injective f ∧ ∀ i j : Fin s, i < j → R (f i) (f j)

/-- A `k`-tuple `t : Fin k → V` is forward-independent with respect to `R` if no forward pair
`i < j` satisfies `R (t i) (t j)`. -/
def IsForwardIndep {V : Type*} (R : V → V → Prop) {k : ℕ} (t : Fin k → V) : Prop :=
  ∀ i j : Fin k, i < j → ¬ R (t i) (t j)

/-- Number of forward-independent `k`-tuples with respect to `R`. -/
noncomputable def fwi {V : Type*} [Fintype V] (R : V → V → Prop) (k : ℕ) : ℕ := by
  classical exact (Finset.univ.filter (fun t : Fin k → V => IsForwardIndep R t)).card

/-- Number of `k`-element independent sets in a finite simple graph `G`. -/
noncomputable def indepCount {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ := by
  classical exact (Finset.univ.filter (fun S : Finset V => G.IsNIndepSet k S)).card

/-! ### Helper definitions and lemmas for Lemma 2.2 -/

/-- Simple graph obtained from a binary relation `R` and a linear ordering `π : V ≃ Fin n`
by keeping forward edges `{u, v}` where `π u < π v` and `R u v`. -/
private def orderedGraph {V : Type*} {n : ℕ} (R : V → V → Prop) (π : V ≃ Fin n) :
    SimpleGraph V where
  Adj u v := (π u < π v ∧ R u v) ∨ (π v < π u ∧ R v u)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> exact lt_irrefl _ hlt⟩

/-- If `R` is `T_s`-free, then `orderedGraph R π` is `K_s`-free for every ordering `π`. -/
private lemma orderedGraph_cliqueFree {V : Type*} {n s : ℕ}
    (R : V → V → Prop) (π : V ≃ Fin n) (hT : IsTransitiveTournamentFree R s) :
    (orderedGraph R π).CliqueFree s := by
  intro S hS
  rw [SimpleGraph.isNClique_iff] at hS
  have hcard : (S.image π).card = s := by
    rw [Finset.card_image_of_injective S π.injective, hS.2]
  let e : Fin s ≃o ↥(S.image π) := (S.image π).orderIsoOfFin hcard
  refine hT ⟨fun i => π.symm (e i).1, ?_, ?_⟩
  · intro i j hij
    have h1 : (e i).1 = (e j).1 := π.symm.injective hij
    exact e.injective (Subtype.ext h1)
  · intro i j hij
    have hlt : (e i).1 < (e j).1 := e.strictMono hij
    have hne : π.symm (e i).1 ≠ π.symm (e j).1 := by
      intro heq
      exact ne_of_lt hlt (π.symm.injective heq)
    have hmem_i : π.symm (e i).1 ∈ S := by
      rcases Finset.mem_image.mp (e i).2 with ⟨u, hu, hπu⟩
      rw [← hπu, Equiv.symm_apply_apply]
      exact hu
    have hmem_j : π.symm (e j).1 ∈ S := by
      rcases Finset.mem_image.mp (e j).2 with ⟨v, hv, hπv⟩
      rw [← hπv, Equiv.symm_apply_apply]
      exact hv
    have hadj : (orderedGraph R π).Adj (π.symm (e i).1) (π.symm (e j).1) :=
      hS.1 hmem_i hmem_j hne
    rcases hadj with ⟨_, hR⟩ | ⟨hgt, _⟩
    · exact hR
    · simp only [Equiv.apply_symm_apply] at hgt
      exact absurd hgt (not_lt_of_gt hlt)

/-- Extend a permutation `σ` of `Fin k` to a permutation of `V` supported on `range t`
for an injective tuple `t : Fin k → V`. -/
private noncomputable def liftPerm {V : Type*} {k : ℕ}
    (t : Fin k → V) (ht : Function.Injective t) (σ : Equiv.Perm (Fin k)) : Equiv.Perm V := by
  classical
  refine
    { toFun := fun v => if h : ∃ i, t i = v then t (σ (Classical.choose h)) else v
      invFun := fun v => if h : ∃ i, t i = v then t (σ.symm (Classical.choose h)) else v
      left_inv := ?_
      right_inv := ?_ }
  · intro v
    by_cases hv : ∃ i, t i = v
    · rcases hv with ⟨i, rfl⟩
      have h1 : ∃ j, t j = t i := ⟨i, rfl⟩
      have hc1 : Classical.choose h1 = i := ht (Classical.choose_spec h1)
      have h2 : ∃ j, t j = t (σ i) := ⟨σ i, rfl⟩
      have hc2 : Classical.choose h2 = σ i := ht (Classical.choose_spec h2)
      simp only [h1, hc1, h2, hc2, ↓reduceDIte, Equiv.symm_apply_apply]
    · simp only [hv, ↓reduceDIte]
  · intro v
    by_cases hv : ∃ i, t i = v
    · rcases hv with ⟨i, rfl⟩
      have h1 : ∃ j, t j = t i := ⟨i, rfl⟩
      have hc1 : Classical.choose h1 = i := ht (Classical.choose_spec h1)
      have h2 : ∃ j, t j = t (σ.symm i) := ⟨σ.symm i, rfl⟩
      have hc2 : Classical.choose h2 = σ.symm i := ht (Classical.choose_spec h2)
      simp only [h1, hc1, h2, hc2, ↓reduceDIte, Equiv.apply_symm_apply]
    · simp only [hv, ↓reduceDIte]

private lemma liftPerm_apply_t {V : Type*} {k : ℕ}
    (t : Fin k → V) (ht : Function.Injective t) (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    liftPerm t ht σ (t i) = t (σ i) := by
  classical
  change (if h : ∃ j, t j = t i then t (σ (Classical.choose h)) else t i) = t (σ i)
  have h : ∃ j, t j = t i := ⟨i, rfl⟩
  have hc : Classical.choose h = i := ht (Classical.choose_spec h)
  simp only [h, hc, ↓reduceDIte]

private lemma liftPerm_apply_not_mem {V : Type*} {k : ℕ}
    (t : Fin k → V) (ht : Function.Injective t) (σ : Equiv.Perm (Fin k)) {v : V}
    (hv : ¬ ∃ i, t i = v) :
    liftPerm t ht σ v = v := by
  classical
  change (if h : ∃ j, t j = v then t (σ (Classical.choose h)) else v) = v
  simp only [hv, ↓reduceDIte]

private lemma liftPerm_symm {V : Type*} {k : ℕ}
    (t : Fin k → V) (ht : Function.Injective t) (σ : Equiv.Perm (Fin k)) :
    (liftPerm t ht σ).symm = liftPerm t ht σ.symm := by
  ext v
  by_cases hv : ∃ i, t i = v
  · rcases hv with ⟨i, rfl⟩
    rw [Equiv.symm_apply_eq, liftPerm_apply_t, liftPerm_apply_t, Equiv.apply_symm_apply]
  · rw [Equiv.symm_apply_eq, liftPerm_apply_not_mem t ht σ.symm hv,
      liftPerm_apply_not_mem t ht σ hv]

/-- Two strictly monotone maps `Fin k → Fin n` with the same image are equal. -/
private lemma strictMono_eq_of_image_eq {k n : ℕ} {f g : Fin k → Fin n}
    (hf : StrictMono f) (hg : StrictMono g)
    (himg : Finset.univ.image f = Finset.univ.image g) : f = g := by
  funext i
  suffices ∀ m (hm : m < k), f ⟨m, hm⟩ = g ⟨m, hm⟩ from this i.1 i.2
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    let i : Fin k := ⟨m, hm⟩
    have hfi : f i ∈ Finset.univ.image g := by
      rw [← himg]
      exact Finset.mem_image_of_mem f (Finset.mem_univ i)
    rcases Finset.mem_image.mp hfi with ⟨j, _, hgj⟩
    rcases lt_trichotomy j i with hji | rfl | hij
    · have hfg : f j = g j := ih j.1 hji j.2
      rw [← hfg] at hgj
      exact absurd hgj (ne_of_lt (hf hji))
    · exact hgj.symm
    · have hgi : g i ∈ Finset.univ.image f := by
        rw [himg]
        exact Finset.mem_image_of_mem g (Finset.mem_univ i)
      rcases Finset.mem_image.mp hgi with ⟨r, _, hfr⟩
      rcases lt_or_ge r i with hri | hir
      · have hfg : f r = g r := ih r.1 hri r.2
        rw [hfg] at hfr
        exact absurd hfr (ne_of_lt (hg hri))
      · have h1 : f i ≤ f r := hf.monotone hir
        have h2 : g i < g j := hg hij
        rw [hfr] at h1
        rw [hgj] at h2
        exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)

/-- For any injective `k`-tuple `t`, exactly a `1 / k!` fraction of all orderings `π : V ≃ Fin n`
make `π ∘ t` strictly increasing. -/
private lemma card_strictMono_orderings {V : Type*} [Fintype V] [DecidableEq V] {k n : ℕ}
    (t : Fin k → V) (ht : Function.Injective t) :
    k.factorial *
        (Finset.univ.filter (fun π : V ≃ Fin n => StrictMono (π ∘ t))).card =
      Fintype.card (V ≃ Fin n) := by
  classical
  let A := {π : V ≃ Fin n // StrictMono (π ∘ t)}
  have hcardA : Fintype.card A =
      (Finset.univ.filter (fun π : V ≃ Fin n => StrictMono (π ∘ t))).card := by
    rw [Fintype.card_subtype]
  suffices hbij : Nonempty (A × Equiv.Perm (Fin k) ≃ (V ≃ Fin n)) by
    rcases hbij with ⟨Φ⟩
    have h := Fintype.card_congr Φ
    rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, hcardA, mul_comm] at h
    exact h
  -- Construct the bijection `(⟨π, hπ⟩, σ) ↦ (liftPerm t ht σ).trans π`.
  let toFun : A × Equiv.Perm (Fin k) → (V ≃ Fin n) :=
    fun p => (liftPerm t ht p.2).trans p.1.1
  let invFun : (V ≃ Fin n) → A × Equiv.Perm (Fin k) := fun ψ =>
    let S : Finset (Fin n) := Finset.univ.image (ψ ∘ t)
    have hScard : S.card = k := by
      rw [Finset.card_image_of_injective _ (ψ.injective.comp ht), Finset.card_fin]
    let e : Fin k ≃o ↥S := S.orderIsoOfFin hScard
    let f : Fin k ≃ ↥S :=
      Equiv.ofBijective (fun i => ⟨ψ (t i), Finset.mem_image_of_mem (ψ ∘ t) (Finset.mem_univ i)⟩)
        ⟨fun i j hij => (ψ.injective.comp ht) (congrArg Subtype.val hij),
         fun ⟨y, hy⟩ => by
           rcases Finset.mem_image.mp hy with ⟨i, _, hi⟩
           exact ⟨i, Subtype.ext hi⟩⟩
    let σ : Equiv.Perm (Fin k) := f.trans e.toEquiv.symm
    let π : V ≃ Fin n := (liftPerm t ht σ.symm).trans ψ
    have hπ : StrictMono (π ∘ t) := by
      intro i j hij
      change ψ (liftPerm t ht σ.symm (t i)) < ψ (liftPerm t ht σ.symm (t j))
      rw [liftPerm_apply_t, liftPerm_apply_t]
      have hval : ∀ x : Fin k, ψ (t (σ.symm x)) = (e x).1 := by
        intro x
        have hfx : f (σ.symm x) = e x := by
          have : e.toEquiv.symm (f (σ.symm x)) = x := by
            change σ (σ.symm x) = x
            exact Equiv.apply_symm_apply σ x
          exact (Equiv.symm_apply_eq e.toEquiv).mp this
        exact congrArg Subtype.val hfx
      rw [hval i, hval j]
      exact e.strictMono hij
    (⟨π, hπ⟩, σ)
  refine ⟨⟨toFun, invFun, ?_, ?_⟩⟩
  · -- Left inverse: `invFun (toFun (⟨π, hπ⟩, σ)) = (⟨π, hπ⟩, σ)`.
    rintro ⟨⟨π, hπ⟩, σ⟩
    set ψ := toFun (⟨π, hπ⟩, σ)
    set res := invFun ψ
    have hright : toFun res = ψ := by
      dsimp only [toFun, res, invFun]
      ext v
      simp only [Equiv.trans_apply]
      rw [← liftPerm_symm, Equiv.symm_apply_apply]
    have himg : Finset.univ.image (res.1.1 ∘ t) = Finset.univ.image (π ∘ t) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      constructor
      · rintro ⟨i, hi⟩
        refine ⟨σ (res.2.symm i), ?_⟩
        have h1 := congrArg (fun (e : V ≃ Fin n) => e (t (res.2.symm i))) hright
        dsimp only [toFun, ψ] at h1
        simp only [Equiv.trans_apply, liftPerm_apply_t, Equiv.apply_symm_apply] at h1
        rw [← h1, hi]
      · rintro ⟨i, hi⟩
        refine ⟨res.2 (σ.symm i), ?_⟩
        have h1 := congrArg (fun (e : V ≃ Fin n) => e (t (σ.symm i))) hright
        dsimp only [toFun, ψ] at h1
        simp only [Equiv.trans_apply, liftPerm_apply_t, Equiv.apply_symm_apply] at h1
        rw [h1, hi]
    have hcomp : res.1.1 ∘ t = π ∘ t :=
      strictMono_eq_of_image_eq res.1.2 hπ himg
    have hσ : res.2 = σ := by
      ext i
      have h1 := congrArg (fun (e : V ≃ Fin n) => e (t i)) hright
      dsimp only [toFun, ψ] at h1
      simp only [Equiv.trans_apply, liftPerm_apply_t] at h1
      have h2 : π (t (res.2 i)) = π (t (σ i)) := by
        have := congrFun hcomp (res.2 i)
        simp only [Function.comp_apply] at this
        rw [← this, h1]
      exact congrArg Fin.val ((π.injective.comp ht) h2)
    have hπeq : res.1.1 = π := by
      ext v
      have h1 := congrArg (fun (e : V ≃ Fin n) => e (liftPerm t ht σ.symm v)) hright
      dsimp only [toFun, ψ] at h1
      rw [hσ] at h1
      simp only [Equiv.trans_apply] at h1
      rw [← liftPerm_symm, Equiv.apply_symm_apply] at h1
      exact congrArg Fin.val h1
    exact Prod.ext (Subtype.ext hπeq) hσ
  · -- Right inverse: `toFun (invFun ψ) = ψ`.
    intro ψ
    dsimp only [toFun, invFun]
    ext v
    simp only [Equiv.trans_apply]
    rw [← liftPerm_symm, Equiv.symm_apply_apply]

open Classical in
/-- For each ordering `π`, every `k`-independent set of `orderedGraph R π` maps injectively
to an injective forward-independent `k`-tuple that is strictly increasing under `π`. -/
private lemma indepCount_orderedGraph_le {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
    (R : V → V → Prop) (π : V ≃ Fin n) :
    indepCount (orderedGraph R π) k ≤
      (Finset.univ.filter (fun t : Fin k → V =>
        IsForwardIndep R t ∧ Function.Injective t ∧ StrictMono (π ∘ t))).card := by
  let A := Finset.univ.filter (fun S : Finset V => (orderedGraph R π).IsNIndepSet k S)
  let B := Finset.univ.filter (fun t : Fin k → V =>
    IsForwardIndep R t ∧ Function.Injective t ∧ StrictMono (π ∘ t))
  have hA_eq : indepCount (orderedGraph R π) k = A.card := by
    unfold indepCount
    congr 1
    exact Finset.filter_congr_decidable _ _ _
  rw [hA_eq]
  by_cases hA : A.Nonempty
  · rcases hA with ⟨S₀, hS₀⟩
    have hS₀' : (orderedGraph R π).IsNIndepSet k S₀ := (Finset.mem_filter.mp hS₀).2
    rw [SimpleGraph.isNIndepSet_iff] at hS₀'
    have hcard₀ : (S₀.image π).card = k := by
      rw [Finset.card_image_of_injective S₀ π.injective, hS₀'.2]
    let d : Fin k → V := fun i => π.symm ((S₀.image π).orderIsoOfFin hcard₀ i).1
    refine Finset.card_le_card_of_injOn
      (f := fun S =>
        if h : (S.image π).card = k then
          fun i => π.symm ((S.image π).orderIsoOfFin h i).1
        else d)
      ?_ ?_
    · intro S hS
      have hS' : (orderedGraph R π).IsNIndepSet k S := (Finset.mem_filter.mp hS).2
      rw [SimpleGraph.isNIndepSet_iff] at hS'
      have hcard : (S.image π).card = k := by
        rw [Finset.card_image_of_injective S π.injective, hS'.2]
      simp only [hcard, ↓reduceDIte]
      set e := (S.image π).orderIsoOfFin hcard
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · intro i j hij hR
        have hlt : (e i).1 < (e j).1 := e.strictMono hij
        have hmem_i : π.symm (e i).1 ∈ S := by
          rcases Finset.mem_image.mp (e i).2 with ⟨u, hu, hπu⟩
          rw [← hπu, Equiv.symm_apply_apply]
          exact hu
        have hmem_j : π.symm (e j).1 ∈ S := by
          rcases Finset.mem_image.mp (e j).2 with ⟨v, hv, hπv⟩
          rw [← hπv, Equiv.symm_apply_apply]
          exact hv
        have hne : π.symm (e i).1 ≠ π.symm (e j).1 := fun heq =>
          ne_of_lt hlt (π.symm.injective heq)
        have hnadj := hS'.1 hmem_i hmem_j hne
        apply hnadj
        left
        simp only [Equiv.apply_symm_apply]
        exact ⟨hlt, hR⟩
      · intro i j hij
        exact e.injective (Subtype.ext (π.symm.injective hij))
      · intro i j hij
        simp only [Function.comp_apply, Equiv.apply_symm_apply]
        exact e.strictMono hij
    · intro S₁ hS₁ S₂ hS₂ hEq
      have hS₁' : (orderedGraph R π).IsNIndepSet k S₁ := (Finset.mem_filter.mp hS₁).2
      have hS₂' : (orderedGraph R π).IsNIndepSet k S₂ := (Finset.mem_filter.mp hS₂).2
      rw [SimpleGraph.isNIndepSet_iff] at hS₁' hS₂'
      have hcard₁ : (S₁.image π).card = k := by
        rw [Finset.card_image_of_injective S₁ π.injective, hS₁'.2]
      have hcard₂ : (S₂.image π).card = k := by
        rw [Finset.card_image_of_injective S₂ π.injective, hS₂'.2]
      simp only [hcard₁, hcard₂, ↓reduceDIte] at hEq
      have hrecover : ∀ (S : Finset V) (hcard : (S.image π).card = k),
          Finset.univ.image (fun i : Fin k => π.symm ((S.image π).orderIsoOfFin hcard i).1) = S := by
        intro S hcard
        ext v
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          rcases Finset.mem_image.mp ((S.image π).orderIsoOfFin hcard i).2 with ⟨u, hu, hπu⟩
          rw [← hπu, Equiv.symm_apply_apply]
          exact hu
        · intro hv
          have hπv : π v ∈ S.image π := Finset.mem_image_of_mem π hv
          refine ⟨((S.image π).orderIsoOfFin hcard).symm ⟨π v, hπv⟩, ?_⟩
          simp only [OrderIso.apply_symm_apply, Equiv.symm_apply_apply]
      rw [← hrecover S₁ hcard₁, ← hrecover S₂ hcard₂, hEq]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.card_empty]
    exact Nat.zero_le _

/-- Bradač Lemma 2.2 (`lem:Ts-free-Ks-free`): if a binary relation `R` on `V` is `T_s`-free,
then there exists a `K_s`-free simple graph `G` on `V` with at most
`(e / k)^k * fwi R k` independent sets of size `k`. -/
theorem exists_cliqueFree_of_T_free {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (s k : ℕ) (hk : 1 ≤ k)
    (hT : IsTransitiveTournamentFree R s) :
    ∃ G : SimpleGraph V, G.CliqueFree s ∧
      (indepCount G k : ℝ) ≤ (Real.exp 1 / (k : ℝ)) ^ k * (fwi R k : ℝ) := by
  classical
  set n := Fintype.card V
  let Tinj : Finset (Fin k → V) :=
    Finset.univ.filter (fun t : Fin k → V => IsForwardIndep R t ∧ Function.Injective t)
  have hTinj_le : Tinj.card ≤ fwi R k := by
    unfold fwi
    refine Finset.card_le_card ?_
    intro t ht
    rw [Finset.mem_filter] at ht ⊢
    exact ⟨Finset.mem_univ _, ht.2.1⟩
  have hsum :
      k.factorial * ∑ π : V ≃ Fin n, indepCount (orderedGraph R π) k ≤
        Fintype.card (V ≃ Fin n) * fwi R k := by
    calc
      k.factorial * ∑ π : V ≃ Fin n, indepCount (orderedGraph R π) k
          ≤ k.factorial * ∑ π : V ≃ Fin n,
              (Finset.univ.filter (fun t : Fin k → V =>
                IsForwardIndep R t ∧ Function.Injective t ∧ StrictMono (π ∘ t))).card := by
            refine Nat.mul_le_mul_left _ (Finset.sum_le_sum fun π _ => ?_)
            exact indepCount_orderedGraph_le R π
      _ = k.factorial * ∑ t ∈ Tinj,
              (Finset.univ.filter (fun π : V ≃ Fin n => StrictMono (π ∘ t))).card := by
            congr 1
            have h1 : ∀ π : V ≃ Fin n,
                (Finset.univ.filter (fun t : Fin k → V =>
                  IsForwardIndep R t ∧ Function.Injective t ∧ StrictMono (π ∘ t))).card =
                ∑ t ∈ Tinj, if StrictMono (π ∘ t) then 1 else 0 := by
              intro π
              rw [Finset.sum_boole, Nat.cast_id]
              congr 1
              ext t
              simp only [Tinj, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
            simp_rw [h1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.sum_boole, Nat.cast_id]
      _ = ∑ t ∈ Tinj, k.factorial *
              (Finset.univ.filter (fun π : V ≃ Fin n => StrictMono (π ∘ t))).card := by
            rw [Finset.mul_sum]
      _ = ∑ _t ∈ Tinj, Fintype.card (V ≃ Fin n) := by
            refine Finset.sum_congr rfl fun t ht => ?_
            exact card_strictMono_orderings t (Finset.mem_filter.mp ht).2.2
      _ = Tinj.card * Fintype.card (V ≃ Fin n) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ = Fintype.card (V ≃ Fin n) * Tinj.card := mul_comm _ _
      _ ≤ Fintype.card (V ≃ Fin n) * fwi R k := Nat.mul_le_mul_left _ hTinj_le
  have hne : (Finset.univ : Finset (V ≃ Fin n)).Nonempty :=
    ⟨Fintype.equivFin V, Finset.mem_univ _⟩
  have hsum' :
      ∑ π ∈ (Finset.univ : Finset (V ≃ Fin n)),
          k.factorial * indepCount (orderedGraph R π) k ≤
        ∑ _π ∈ (Finset.univ : Finset (V ≃ Fin n)), fwi R k := by
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact hsum
  obtain ⟨π, _, hπ⟩ := Finset.exists_le_of_sum_le hne hsum'
  refine ⟨orderedGraph R π, orderedGraph_cliqueFree R π hT, ?_⟩
  have hπR : (k.factorial : ℝ) * (indepCount (orderedGraph R π) k : ℝ) ≤ (fwi R k : ℝ) := by
    exact_mod_cast hπ
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos k
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hexp_bound : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1) ^ k := by
    calc
      (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
        Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
      _ = (Real.exp 1) ^ k := by
        rw [← Real.exp_nat_mul, mul_one]
  have hinv_le : (1 : ℝ) / (k.factorial : ℝ) ≤ (Real.exp 1 / (k : ℝ)) ^ k := by
    rw [div_pow, le_div_iff₀ (pow_pos hk_pos k)]
    simpa [one_div, mul_comm, div_eq_mul_inv] using hexp_bound
  calc
    (indepCount (orderedGraph R π) k : ℝ)
        ≤ (fwi R k : ℝ) / (k.factorial : ℝ) := (le_div_iff₀' hfac_pos).mpr hπR
    _ = (1 / (k.factorial : ℝ)) * (fwi R k : ℝ) := by ring
    _ ≤ (Real.exp 1 / (k : ℝ)) ^ k * (fwi R k : ℝ) :=
        mul_le_mul_of_nonneg_right hinv_le (Nat.cast_nonneg _)

/-! ### Helper lemmas for Lemma 2.3 -/

/-- Bernoulli product weights on subsets of `A` sum to `1`. -/
private lemma sum_powerset_bernoulli {V : Type*} [DecidableEq V] (A : Finset V) (p : ℝ) :
    ∑ T ∈ A.powerset, p ^ T.card * (1 - p) ^ (A.card - T.card) = 1 := by
  induction A using Finset.induction_on with
  | empty =>
    simp
  | @insert a A ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 :
          ∑ T ∈ A.powerset, p ^ T.card * (1 - p) ^ ((insert a A).card - T.card) =
            (1 - p) * ∑ T ∈ A.powerset, p ^ T.card * (1 - p) ^ (A.card - T.card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T hT => ?_
        have hle : T.card ≤ A.card := Finset.card_le_card (Finset.mem_powerset.mp hT)
        rw [Finset.card_insert_of_notMem ha, Nat.succ_sub hle, pow_succ]
        ring
      have h2 :
          ∑ T ∈ A.powerset.image (insert a),
              p ^ T.card * (1 - p) ^ ((insert a A).card - T.card) =
            p * ∑ T ∈ A.powerset, p ^ T.card * (1 - p) ^ (A.card - T.card) := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun T hT => ?_
          have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
          rw [Finset.card_insert_of_notMem haT, Finset.card_insert_of_notMem ha,
            Nat.succ_sub_succ, pow_succ]
          ring
        · intro T₁ hT₁ T₂ hT₂ heq
          have ha₁ : a ∉ T₁ := fun h => ha (Finset.mem_powerset.mp hT₁ h)
          have ha₂ : a ∉ T₂ := fun h => ha (Finset.mem_powerset.mp hT₂ h)
          have := congrArg (fun s => s.erase a) heq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
      rw [h1, h2, ih]
      ring
    · rw [Finset.disjoint_left]
      intro T hT hT'
      rcases Finset.mem_image.mp hT' with ⟨T', _, rfl⟩
      exact ha (Finset.mem_powerset.mp hT (Finset.mem_insert_self a T'))

/-- Marginal probability that a `p`-random subset `U ⊆ V` contains a fixed set `S`. -/
private lemma sum_filter_subset_bernoulli {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (p : ℝ) :
    ∑ U ∈ Finset.univ.filter (fun U : Finset V => S ⊆ U),
        p ^ U.card * (1 - p) ^ (Fintype.card V - U.card) = p ^ S.card := by
  let A : Finset V := Finset.univ \ S
  have hcardA : A.card = Fintype.card V - S.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hbij :
      ∑ U ∈ Finset.univ.filter (fun U : Finset V => S ⊆ U),
          p ^ U.card * (1 - p) ^ (Fintype.card V - U.card) =
        ∑ T ∈ A.powerset,
          p ^ (S ∪ T).card * (1 - p) ^ (Fintype.card V - (S ∪ T).card) := by
    refine (Finset.sum_nbij (fun T => S ∪ T) ?_ ?_ ?_ ?_).symm
    · intro T _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩
    · intro T₁ hT₁ T₂ hT₂ heq
      dsimp only at heq
      have hd₁ : Disjoint S T₁ :=
        Disjoint.mono_right (Finset.mem_powerset.mp hT₁) disjoint_sdiff_self_right
      have hd₂ : Disjoint S T₂ :=
        Disjoint.mono_right (Finset.mem_powerset.mp hT₂) disjoint_sdiff_self_right
      have h1 : (S ∪ T₁) \ S = T₁ := Finset.union_sdiff_cancel_left hd₁
      have h2 : (S ∪ T₂) \ S = T₂ := Finset.union_sdiff_cancel_left hd₂
      rw [← h1, ← h2, heq]
    · intro U hU
      have hSU : S ⊆ U := (Finset.mem_filter.mp hU).2
      refine ⟨U \ S, Finset.mem_powerset.mpr ?_, Finset.union_sdiff_of_subset hSU⟩
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
    · intro _ _
      rfl
  rw [hbij]
  have hrewrite :
      ∑ T ∈ A.powerset, p ^ (S ∪ T).card * (1 - p) ^ (Fintype.card V - (S ∪ T).card) =
        p ^ S.card * ∑ T ∈ A.powerset, p ^ T.card * (1 - p) ^ (A.card - T.card) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hd : Disjoint S T :=
      Disjoint.mono_right (Finset.mem_powerset.mp hT) disjoint_sdiff_self_right
    rw [Finset.card_union_of_disjoint hd, pow_add, hcardA, Nat.sub_sub]
    ring
  rw [hrewrite, sum_powerset_bernoulli A p, mul_one]

/-- Bradač Lemma 2.3 (`lem:sampling-Ks-free`): if `G` is `K_s`-free and `p^k * indepCount G k ≤ 1`,
then `p * |V| - 1 < R(s, k)`. -/
theorem ramsey_lower_of_indep_count {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s k : ℕ) (hk : 1 ≤ k) (hG : G.CliqueFree s)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hind : p ^ k * (indepCount G k : ℝ) ≤ 1) :
    p * (Fintype.card V : ℝ) - 1 < (classicalRamsey s k : ℝ) := by
  classical
  let w : Finset V → ℝ := fun U => p ^ U.card * (1 - p) ^ (Fintype.card V - U.card)
  let Indep : Finset (Finset V) := Finset.univ.filter (fun S : Finset V => G.IsNIndepSet k S)
  let bad : Finset V → Finset (Finset V) := fun U => Indep.filter (fun S => S ⊆ U)
  have hw_nonneg : ∀ U : Finset V, 0 ≤ w U := fun U =>
    mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)
  have hsum_w : ∑ U : Finset V, w U = 1 := by
    have h := sum_filter_subset_bernoulli (∅ : Finset V) p
    simpa [w] using h
  have hsum_card : ∑ U : Finset V, w U * (U.card : ℝ) = p * (Fintype.card V : ℝ) := by
    calc
      ∑ U : Finset V, w U * (U.card : ℝ)
          = ∑ U : Finset V, ∑ v ∈ U, w U := by
            refine Finset.sum_congr rfl fun U _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ U : Finset V, ∑ v : V, if v ∈ U then w U else 0 := by
            refine Finset.sum_congr rfl fun U _ => ?_
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ v : V, ∑ U : Finset V, if v ∈ U then w U else 0 := Finset.sum_comm
      _ = ∑ v : V, ∑ U ∈ Finset.univ.filter (fun U : Finset V => ({v} : Finset V) ⊆ U), w U := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← Finset.sum_filter]
            congr 1
            ext U
            simp [Finset.singleton_subset_iff]
      _ = ∑ _v : V, p := by
            refine Finset.sum_congr rfl fun v _ => ?_
            simpa [w] using sum_filter_subset_bernoulli ({v} : Finset V) p
      _ = p * (Fintype.card V : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hsum_bad :
      ∑ U : Finset V, w U * ((bad U).card : ℝ) = p ^ k * (indepCount G k : ℝ) := by
    calc
      ∑ U : Finset V, w U * ((bad U).card : ℝ)
          = ∑ U : Finset V, ∑ S ∈ bad U, w U := by
            refine Finset.sum_congr rfl fun U _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ U : Finset V, ∑ S ∈ Indep, if S ⊆ U then w U else 0 := by
            refine Finset.sum_congr rfl fun U _ => ?_
            rw [← Finset.sum_filter]
      _ = ∑ S ∈ Indep, ∑ U : Finset V, if S ⊆ U then w U else 0 := Finset.sum_comm
      _ = ∑ S ∈ Indep, ∑ U ∈ Finset.univ.filter (fun U : Finset V => S ⊆ U), w U := by
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [← Finset.sum_filter]
      _ = ∑ _S ∈ Indep, p ^ k := by
            refine Finset.sum_congr rfl fun S hS => ?_
            have hS' : G.IsNIndepSet k S := (Finset.mem_filter.mp hS).2
            rw [SimpleGraph.isNIndepSet_iff] at hS'
            have hScard : S.card = k := hS'.2
            simpa [w, hScard] using sum_filter_subset_bernoulli S p
      _ = p ^ k * (indepCount G k : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
            have hcard_eq : Indep.card = indepCount G k := by
              unfold indepCount
              congr 1
              ext S
              simp [Indep]
            rw [hcard_eq]
  have hexpect :
      ∑ U : Finset V, w U * (p * (Fintype.card V : ℝ) - 1) ≤
        ∑ U : Finset V, w U * ((U.card : ℝ) - ((bad U).card : ℝ)) := by
    have hL :
        ∑ U : Finset V, w U * (p * (Fintype.card V : ℝ) - 1) =
          p * (Fintype.card V : ℝ) - 1 := by
      rw [← Finset.sum_mul, hsum_w, one_mul]
    have hR :
        ∑ U : Finset V, w U * ((U.card : ℝ) - ((bad U).card : ℝ)) =
          p * (Fintype.card V : ℝ) - p ^ k * (indepCount G k : ℝ) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, hsum_card, hsum_bad]
    rw [hL, hR]
    linarith
  -- Extract a subset `U` achieving at least the expectation.
  have hU_exists :
      ∃ U : Finset V, p * (Fintype.card V : ℝ) - 1 ≤ (U.card : ℝ) - ((bad U).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hpos_exists : ∃ U₀ : Finset V, 0 < w U₀ := by
      by_contra hnone
      push Not at hnone
      have hzero : ∑ U : Finset V, w U = 0 :=
        Finset.sum_eq_zero fun U _ => le_antisymm (hnone U) (hw_nonneg U)
      linarith
    rcases hpos_exists with ⟨U₀, hU₀⟩
    have hlt :
        ∑ U : Finset V, w U * ((U.card : ℝ) - ((bad U).card : ℝ)) <
          ∑ U : Finset V, w U * (p * (Fintype.card V : ℝ) - 1) := by
      refine Finset.sum_lt_sum ?_ ⟨U₀, Finset.mem_univ U₀, ?_⟩
      · intro U _
        exact mul_le_mul_of_nonneg_left (le_of_lt (hall U)) (hw_nonneg U)
      · exact mul_lt_mul_of_pos_left (hall U₀) hU₀
    linarith
  rcases hU_exists with ⟨U, hU⟩
  -- Delete one chosen vertex from each `k`-independent set contained in `U`.
  let D : Finset V := (bad U).biUnion fun S => if h : S.Nonempty then {h.choose} else ∅
  have hD_card : D.card ≤ (bad U).card := by
    calc
      D.card ≤ ∑ S ∈ bad U, (if h : S.Nonempty then ({h.choose} : Finset V) else ∅).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ bad U, 1 := by
        refine Finset.sum_le_sum fun S _ => ?_
        split_ifs <;> simp
      _ = (bad U).card := by simp
  let U' : Finset V := U \ D
  have hU'_card_nat : U.card ≤ U'.card + D.card := Finset.card_le_card_sdiff_add_card
  have hU'_card : (U.card : ℝ) - ((bad U).card : ℝ) ≤ (U'.card : ℝ) := by
    have h1 : (U.card : ℝ) ≤ (U'.card : ℝ) + (D.card : ℝ) := by exact_mod_cast hU'_card_nat
    have h2 : (D.card : ℝ) ≤ ((bad U).card : ℝ) := by exact_mod_cast hD_card
    linarith
  -- The induced subgraph on `U'` is `K_s`-free and has no `k`-independent set.
  let H : SimpleGraph ↥U' := G.comap (Function.Embedding.subtype _)
  have hHc : H.CliqueFree s := by
    intro t ht
    refine hG (t.map (Function.Embedding.subtype _)) ?_
    rw [SimpleGraph.isNClique_iff] at ht ⊢
    refine ⟨?_, by simp [ht.2]⟩
    intro x hx y hy hxy
    rw [Finset.coe_map, Set.mem_image] at hx hy
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    exact ht.1 ha hb (fun heq => hxy (congrArg Subtype.val heq))
  have hHi : H.IndepSetFree k := by
    intro t ht
    let S : Finset V := t.map (Function.Embedding.subtype _)
    have hS_indep : G.IsNIndepSet k S := by
      rw [SimpleGraph.isNIndepSet_iff] at ht ⊢
      refine ⟨?_, by simp [S, ht.2]⟩
      intro x hx y hy hxy
      rw [Finset.coe_map, Set.mem_image] at hx hy
      rcases hx with ⟨a, ha, rfl⟩
      rcases hy with ⟨b, hb, rfl⟩
      exact ht.1 ha hb (fun heq => hxy (congrArg Subtype.val heq))
    have hS_sub_U' : S ⊆ U' := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
      exact a.2
    have hS_bad : S ∈ bad U := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_indep⟩, ?_⟩
      exact hS_sub_U'.trans Finset.sdiff_subset
    have hS_ne : S.Nonempty := by
      rw [← Finset.card_pos]
      have hScard : S.card = k := by
        rw [SimpleGraph.isNIndepSet_iff] at hS_indep
        exact hS_indep.2
      omega
    have hv_mem_S : hS_ne.choose ∈ S := hS_ne.choose_spec
    have hv_mem_D : hS_ne.choose ∈ D := by
      refine Finset.mem_biUnion.mpr ⟨S, hS_bad, ?_⟩
      simp [hS_ne]
    exact (Finset.mem_sdiff.mp (hS_sub_U' hv_mem_S)).2 hv_mem_D
  have hlt_nat : U'.card < classicalRamsey s k :=
    lt_classicalRamsey_of_witness H (by simp) hHc hHi
  have hlt_real : (U'.card : ℝ) < (classicalRamsey s k : ℝ) := by exact_mod_cast hlt_nat
  linarith

/-! ### Helper definitions and lemmas for Lemma 2.6 -/

/-- A tuple `t : Fin m → V` matches a boolean signature `z : Fin m → Bool` if its unmarked steps
are precisely the indices `i` where `z i = true`. -/
private def MatchesSig {V : Type*} (Marked : ∀ m : ℕ, (Fin m → V) → V → Prop) {m : ℕ}
    (z : Fin m → Bool) (t : Fin m → V) : Prop :=
  ∀ i : Fin m, (¬ Marked i.1 (fun j : Fin i.1 => t ⟨j.1, lt_trans j.2 i.2⟩) (t i)) ↔ z i = true

/-- Number of `true` entries in a boolean signature `z : Fin m → Bool`. -/
private def uCount {m : ℕ} (z : Fin m → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => z i = true)).card

private lemma uCount_le {m : ℕ} (z : Fin m → Bool) : uCount z ≤ m := by
  calc
    uCount z ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
    _ = m := Finset.card_fin m

private lemma uCount_succ {m : ℕ} (z : Fin (m + 1) → Bool) :
    uCount z = uCount (fun i : Fin m => z i.castSucc) + if z (Fin.last m) = true then 1 else 0 := by
  unfold uCount
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]

open Classical in
/-- Inductive signature-level bound for Lemma 2.6: valid `m`-tuples matching signature `z`
number at most `Δ^(uCount z) * h^(m - uCount z)`. -/
private lemma card_valid_matchesSig_le {V : Type*} [Fintype V]
    (Valid : ∀ m : ℕ, (Fin m → V) → Prop)
    (hprefix : ∀ (m : ℕ) (t : Fin (m + 1) → V), Valid (m + 1) t → Valid m (fun i => t i.castSucc))
    (Marked : ∀ m : ℕ, (Fin m → V) → V → Prop)
    (Δ h : ℕ)
    (hchildren : ∀ (m : ℕ) (t : Fin m → V), Valid m t →
      (Finset.univ.filter (fun v : V => Valid (m + 1) (Fin.snoc t v))).card ≤ Δ)
    (hmarked : ∀ (m : ℕ) (t : Fin m → V), Valid m t →
      (Finset.univ.filter (fun v : V => Valid (m + 1) (Fin.snoc t v) ∧ Marked m t v)).card ≤ h) :
    ∀ (m : ℕ) (z : Fin m → Bool),
      (Finset.univ.filter (fun t : Fin m → V => Valid m t ∧ MatchesSig Marked z t)).card ≤
        Δ ^ uCount z * h ^ (m - uCount z) := by
  intro m
  induction m with
  | zero =>
    intro z
    have h1 : (Finset.univ.filter (fun t : Fin 0 → V => Valid 0 t ∧ MatchesSig Marked z t)).card ≤
        (Finset.univ : Finset (Fin 0 → V)).card := Finset.card_filter_le _ _
    have hu : uCount z = 0 := Nat.eq_zero_of_le_zero (uCount_le z)
    simpa [hu] using h1
  | succ m ih =>
    intro z
    let z' : Fin m → Bool := fun i => z i.castSucc
    let b : Bool := z (Fin.last m)
    let Sm1 := Finset.univ.filter (fun t : Fin (m + 1) → V => Valid (m + 1) t ∧ MatchesSig Marked z t)
    let Sm := Finset.univ.filter (fun t : Fin m → V => Valid m t ∧ MatchesSig Marked z' t)
    let Fiber : (Fin m → V) → Finset V := fun t' =>
      Finset.univ.filter (fun v : V => Valid (m + 1) (Fin.snoc t' v) ∧ ((¬ Marked m t' v) ↔ b = true))
    have hinj : Sm1.card ≤ (Sm.sigma Fiber).card := by
      refine Finset.card_le_card_of_injOn
        (f := fun t : Fin (m + 1) → V => (⟨Fin.init t, t (Fin.last m)⟩ : Σ _ : Fin m → V, V))
        ?_ ?_
      · intro t ht
        rcases (Finset.mem_filter.mp ht).2 with ⟨hval, hsig⟩
        have hsnoc : Fin.snoc (Fin.init t) (t (Fin.last m)) = t := Fin.snoc_init_self t
        refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprefix m t hval, ?_⟩
          intro i
          exact hsig i.castSucc
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · rw [hsnoc]
            exact hval
          · have hinit : (fun j : Fin m => t ⟨j.1, lt_trans j.2 (Fin.last m).2⟩) = Fin.init t :=
              funext fun j => congrArg t (Fin.ext rfl)
            have hlast := hsig (Fin.last m)
            dsimp only [Fin.val_last] at hlast
            rw [hinit] at hlast
            exact hlast
      · intro t₁ _ t₂ _ heq
        have h1 : Fin.init t₁ = Fin.init t₂ := congrArg Sigma.fst heq
        have h2 : t₁ (Fin.last m) = t₂ (Fin.last m) := by
          simpa using congrArg Sigma.snd heq
        rw [← Fin.snoc_init_self t₁, ← Fin.snoc_init_self t₂, h1, h2]
    rw [Finset.card_sigma] at hinj
    have hih := ih z'
    have huc := uCount_succ z
    have hle_m : uCount z' ≤ m := uCount_le z'
    cases hb : b
    · -- `b = false`: last step must be marked, giving at most `h` children per parent.
      have hfib : ∀ t' ∈ Sm, (Fiber t').card ≤ h := by
        intro t' ht'
        have hval' : Valid m t' := (Finset.mem_filter.mp ht').2.1
        calc
          (Fiber t').card ≤ (Finset.univ.filter (fun v : V =>
              Valid (m + 1) (Fin.snoc t' v) ∧ Marked m t' v)).card := by
            refine Finset.card_le_card fun v hv => ?_
            rcases (Finset.mem_filter.mp hv).2 with ⟨hv1, hv2⟩
            rw [hb] at hv2
            have hmk : Marked m t' v := by
              by_contra hnm
              exact Bool.noConfusion (hv2.mp hnm)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1, hmk⟩
          _ ≤ h := hmarked m t' hval'
      have hsum_le : ∑ t' ∈ Sm, (Fiber t').card ≤ Sm.card * h := by
        calc
          ∑ t' ∈ Sm, (Fiber t').card ≤ ∑ _t' ∈ Sm, h := Finset.sum_le_sum hfib
          _ = Sm.card * h := by rw [Finset.sum_const, smul_eq_mul]
      have huc' : uCount z = uCount z' := by simpa [b, hb, z'] using huc
      calc
        Sm1.card ≤ Sm.card * h := le_trans hinj hsum_le
        _ ≤ (Δ ^ uCount z' * h ^ (m - uCount z')) * h := Nat.mul_le_mul_right h hih
        _ = Δ ^ uCount z * h ^ (m + 1 - uCount z) := by
          rw [huc', Nat.succ_sub hle_m, pow_succ]
          ring
    · -- `b = true`: last step is unmarked, giving at most `Δ` children per parent.
      have hfib : ∀ t' ∈ Sm, (Fiber t').card ≤ Δ := by
        intro t' ht'
        have hval' : Valid m t' := (Finset.mem_filter.mp ht').2.1
        calc
          (Fiber t').card ≤ (Finset.univ.filter (fun v : V =>
              Valid (m + 1) (Fin.snoc t' v))).card := by
            refine Finset.card_le_card fun v hv => ?_
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.1⟩
          _ ≤ Δ := hchildren m t' hval'
      have hsum_le : ∑ t' ∈ Sm, (Fiber t').card ≤ Sm.card * Δ := by
        calc
          ∑ t' ∈ Sm, (Fiber t').card ≤ ∑ _t' ∈ Sm, Δ := Finset.sum_le_sum hfib
          _ = Sm.card * Δ := by rw [Finset.sum_const, smul_eq_mul]
      have huc' : uCount z = uCount z' + 1 := by simpa [b, hb, z'] using huc
      calc
        Sm1.card ≤ Sm.card * Δ := le_trans hinj hsum_le
        _ ≤ (Δ ^ uCount z' * h ^ (m - uCount z')) * Δ := Nat.mul_le_mul_right Δ hih
        _ = Δ ^ uCount z * h ^ (m + 1 - uCount z) := by
          rw [huc', Nat.succ_sub_succ, pow_succ]
          ring

open Classical in
/-- Bradač Lemma 2.6 (`lem:tree-counting`): in a prefix-closed tree of `k`-tuples where every
valid tuple has at most `Δ` valid extensions, at most `h ≤ Δ` marked valid extensions, and
at most `w ≤ k` unmarked steps along its path, there are at most `2^k * Δ^w * h^(k - w)`
valid `k`-tuples. -/
theorem tuple_tree_counting {V : Type*} [Fintype V] [DecidableEq V]
    (Valid : ∀ m : ℕ, (Fin m → V) → Prop)
    (hprefix : ∀ (m : ℕ) (t : Fin (m + 1) → V), Valid (m + 1) t → Valid m (fun i => t i.castSucc))
    (Marked : ∀ m : ℕ, (Fin m → V) → V → Prop)
    (Δ h w : ℕ) (hhΔ : h ≤ Δ)
    (hchildren : ∀ (m : ℕ) (t : Fin m → V), Valid m t →
      (Finset.univ.filter (fun v : V => Valid (m + 1) (Fin.snoc t v))).card ≤ Δ)
    (hmarked : ∀ (m : ℕ) (t : Fin m → V), Valid m t →
      (Finset.univ.filter (fun v : V => Valid (m + 1) (Fin.snoc t v) ∧ Marked m t v)).card ≤ h)
    (hunmarked : ∀ (m : ℕ) (t : Fin m → V), Valid m t →
      (Finset.univ.filter (fun i : Fin m => ¬ Marked i.1 (fun j : Fin i.1 => t ⟨j.1, lt_trans j.2 i.2⟩) (t i))).card ≤ w)
    (k : ℕ) (hwk : w ≤ k) :
    (Finset.univ.filter (fun t : Fin k → V => Valid k t)).card ≤ 2 ^ k * Δ ^ w * h ^ (k - w) := by
  let T := Finset.univ.filter (fun t : Fin k → V => Valid k t)
  let sig : (Fin k → V) → (Fin k → Bool) := fun t i =>
    decide (¬ Marked i.1 (fun j : Fin i.1 => t ⟨j.1, lt_trans j.2 i.2⟩) (t i))
  have hpart : T.card = ∑ z : Fin k → Bool, (T.filter (fun t => sig t = z)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext t
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun ht => ⟨sig t, ht, rfl⟩, fun ⟨_, ht, _⟩ => ht⟩
    · intro z₁ _ z₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      exact hne ((Finset.mem_filter.mp ht₁).2.symm.trans (Finset.mem_filter.mp ht₂).2)
  have hfiber_le : ∀ z : Fin k → Bool,
      (T.filter (fun t => sig t = z)).card ≤ Δ ^ w * h ^ (k - w) := by
    intro z
    by_cases hzw : uCount z ≤ w
    · have hsub : T.filter (fun t => sig t = z) ⊆
          Finset.univ.filter (fun t : Fin k → V => Valid k t ∧ MatchesSig Marked z t) := by
        intro t ht
        rcases Finset.mem_filter.mp ht with ⟨htT, hsig⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp htT).2, ?_⟩
        intro i
        have hi : sig t i = z i := congrFun hsig i
        simp only [sig] at hi
        rw [← hi]
        simp
      have hcard := le_trans (Finset.card_le_card hsub)
        (card_valid_matchesSig_le Valid hprefix Marked Δ h hchildren hmarked k z)
      have hmono : Δ ^ uCount z * h ^ (k - uCount z) ≤ Δ ^ w * h ^ (k - w) := by
        have hsplit : k - uCount z = (w - uCount z) + (k - w) := by omega
        have hw_split : w = uCount z + (w - uCount z) := by omega
        calc
          Δ ^ uCount z * h ^ (k - uCount z)
              = Δ ^ uCount z * h ^ (w - uCount z) * h ^ (k - w) := by
                rw [hsplit, pow_add, mul_assoc]
          _ ≤ Δ ^ uCount z * Δ ^ (w - uCount z) * h ^ (k - w) := by
                gcongr
          _ = Δ ^ w * h ^ (k - w) := by
                rw [← pow_add, ← hw_split]
      exact le_trans hcard hmono
    · have hempty : T.filter (fun t => sig t = z) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro t ht
        rcases Finset.mem_filter.mp ht with ⟨htT, hsig⟩
        have hval : Valid k t := (Finset.mem_filter.mp htT).2
        have hcnt : uCount z ≤ w := by
          have hu := hunmarked k t hval
          have heq : uCount z = (Finset.univ.filter (fun i : Fin k =>
              ¬ Marked i.1 (fun j : Fin i.1 => t ⟨j.1, lt_trans j.2 i.2⟩) (t i))).card := by
            unfold uCount
            congr 1
            ext i
            have hi : sig t i = z i := congrFun hsig i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← hi]
            simp [sig]
          rw [heq]
          exact hu
        exact hzw hcnt
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
  calc
    T.card = ∑ z : Fin k → Bool, (T.filter (fun t => sig t = z)).card := hpart
    _ ≤ ∑ _z : Fin k → Bool, (Δ ^ w * h ^ (k - w)) := Finset.sum_le_sum fun z _ => hfiber_le z
    _ = 2 ^ k * Δ ^ w * h ^ (k - w) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        smul_eq_mul, mul_assoc]

end JSP000819
