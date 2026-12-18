module

public import JSP000819.PolarityGraph
public import JSP000819.Probabilistic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
# JSP-000819 / Erdős Problem #986: The Polarity Digraph `D*(t, q)`

Formalizes Bradač's directed graph `D*(t, q)` built on orthogonal pairs of points in the finite
projective space `PG(t, q)` (`arXiv:2605.28793`, Section 2.2):
- `DStarVert` and `DStarArc`: vertices `(a, b)` with `a ⊥ b`, and arcs `(a, b) → (a', b')`
  when `a ⊥ b'` and `a' ⊄ b` (`¬ ortho a' b`).
- `card_DStarVert_eq`: exact vertex count `|V(D*(t, q))| = pgCard t q * pgDeg t q`.
- `DStar_T_free` (Lemma 2.10, `lem:Ts1-free`): `D*(t, q)` has no transitive `(t + 1)`-tournament.
- `fwi_DStar_bound` (Lemma 2.11, `lem:fw-ind-sets-s1`): upper bound `(C * q^t)^k` on the number of
  forward-independent `k`-tuples in `D*(t, q)` via subspace marking and `tuple_tree_counting`.
-/

@[expose] public section

namespace JSP000819

/-! ### Definition of `D*(t, q)` and Vertex Count -/

/-- Vertices of the digraph `D*(t, q)`: ordered orthogonal pairs `(a, b)` in `PG(t, q)`. -/
abbrev DStarVert (t q : ℕ) := { p : PG t q × PG t q // ortho p.1 p.2 }

/-- Directed arc relation of `D*(t, q)`: `(a, b) → (a', b')` iff `a ⊥ b'` and `¬ (a' ⊥ b)`. -/
def DStarArc {t q : ℕ} (u v : DStarVert t q) : Prop :=
  ortho u.1.1 v.1.2 ∧ ¬ ortho v.1.1 u.1.2

/-- Exact number of vertices of `D*(t, q)`. -/
lemma card_DStarVert_eq (t q : ℕ) [Fact q.Prime] :
    Fintype.card (DStarVert t q) = pgCard t q * pgDeg t q := by
  rw [Fintype.card_subtype]
  have hcard :
      (Finset.univ.filter (fun p : PG t q × PG t q => ortho p.1 p.2)).card =
        ∑ a : PG t q, (Finset.univ.filter (fun b : PG t q => ortho a b)).card := by
    simp only [Finset.card_filter, Fintype.sum_prod_type]
  rw [hcard]
  simp_rw [card_ortho_eq t q]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, card_PG_eq]

/-! ### Lemma 2.10: `D*(t, q)` is `T_{t+1}`-Free -/

private lemma dotProd_sum_right {t q : ℕ} {ι : Type*} (s : Finset ι)
    (x : Vec t q) (f : ι → Vec t q) :
    dotProd x (∑ j ∈ s, f j) = ∑ j ∈ s, dotProd x (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dotProd_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, dotProd_add_right, ih, Finset.sum_insert ha]

/-- Bradač Lemma 2.10 (`lem:Ts1-free`): `D*(t, q)` contains no transitive `(t + 1)`-tournament. -/
theorem DStar_T_free (t q : ℕ) [Fact q.Prime] :
    IsTransitiveTournamentFree (@DStarArc t q) (t + 1) := by
  rintro ⟨f, _, hf⟩
  let x : Fin (t + 1) → Vec t q := fun i => (f i).1.1.1
  let y : Fin (t + 1) → Vec t q := fun i => (f i).1.2.1
  have hdiag : ∀ i : Fin (t + 1), dotProd (x i) (y i) = 0 := fun i => (f i).2
  have hupper : ∀ i j : Fin (t + 1), i ≤ j → dotProd (x i) (y j) = 0 := by
    intro i j hij
    rcases lt_or_eq_of_le hij with hlt | rfl
    · exact (hf i j hlt).1
    · exact hdiag i
  have hlower : ∀ i j : Fin (t + 1), i < j → dotProd (x j) (y i) ≠ 0 :=
    fun i j hij => (hf i j hij).2
  have hli : LinearIndependent (ZMod q) y := by
    rw [Fintype.linearIndependent_iff]
    intro c hsum
    by_contra hnot
    push Not at hnot
    let S : Finset (Fin (t + 1)) := Finset.univ.filter (fun j => c j ≠ 0)
    have hS : S.Nonempty := by
      rcases hnot with ⟨j, hj⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let i : Fin (t + 1) := S.min' hS
    have hi_ne : c i ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hlt_zero : ∀ j : Fin (t + 1), j < i → c j = 0 := by
      intro j hj
      by_contra hcj
      exact not_lt_of_ge (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩)) hj
    by_cases hit : i.1 = t
    · have hsingle : (∑ j : Fin (t + 1), c j • y j) = c i • y i := by
        refine Finset.sum_eq_single i (fun j _ hji => ?_) (fun h => absurd (Finset.mem_univ i) h)
        have hjlt : j < i := by
          have : j.1 ≠ i.1 := fun heq => hji (Fin.ext heq)
          exact Fin.lt_def.mpr (by omega)
        rw [hlt_zero j hjlt, zero_smul]
      rw [hsingle] at hsum
      rcases smul_eq_zero.mp hsum with hci | hyi
      · exact hi_ne hci
      · exact (f i).1.2.ne_zero hyi
    · have hilt : i.1 < t := by omega
      let i' : Fin (t + 1) := ⟨i.1 + 1, by omega⟩
      have hii' : i < i' := Fin.lt_def.mpr (by simp [i'])
      have hdot : dotProd (x i') (∑ j : Fin (t + 1), c j • y j) = 0 := by
        rw [hsum, dotProd_zero_right]
      rw [dotProd_sum_right] at hdot
      simp_rw [dotProd_smul_right] at hdot
      have hsingle : (∑ j : Fin (t + 1), c j * dotProd (x i') (y j)) = c i * dotProd (x i') (y i) := by
        refine Finset.sum_eq_single i (fun j _ hji => ?_) (fun h => absurd (Finset.mem_univ i) h)
        rcases lt_or_gt_of_ne hji with hjlt | hjgt
        · rw [hlt_zero j hjlt, zero_mul]
        · have hi'le : i' ≤ j := Fin.le_def.mpr (by
            have : i.1 < j.1 := hjgt
            dsimp only [i']
            omega)
          rw [hupper i' j hi'le, mul_zero]
      rw [hsingle] at hdot
      rcases mul_eq_zero.mp hdot with hci | hxy
      · exact hi_ne hci
      · exact hlower i i' hii' hxy
  -- Every `y j` lies in the kernel of `v ↦ dotProd (x 0) v`, contradicting `finrank` and `x 0 ≠ 0`.
  let φ : Vec t q →ₗ[ZMod q] ZMod q :=
    { toFun := fun v => dotProd (x 0) v
      map_add' := fun v₁ v₂ => dotProd_add_right (x 0) v₁ v₂
      map_smul' := fun c v => by simp [dotProd_smul_right] }
  have hle_ker : Submodule.span (ZMod q) (Set.range y) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    change dotProd (x 0) (y j) = 0
    exact hupper 0 j (Fin.zero_le j)
  have hspan_rank : Module.finrank (ZMod q) (Submodule.span (ZMod q) (Set.range y)) = t + 1 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hker_ge : t + 1 ≤ Module.finrank (ZMod q) (LinearMap.ker φ) :=
    le_trans (le_of_eq hspan_rank.symm) (Submodule.finrank_mono hle_ker)
  have hker_ne_top : LinearMap.ker φ ≠ ⊤ := by
    intro htop
    have hx0 : x 0 ≠ 0 := (f 0).1.1.ne_zero
    have hex : ∃ k : Fin (t + 1), x 0 k ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hx0
      ext k
      exact hall k
    rcases hex with ⟨k, hk⟩
    have hmem : Pi.single k (1 : ZMod q) ∈ LinearMap.ker φ := by
      rw [htop]
      trivial
    have hval : dotProd (x 0) (Pi.single k (1 : ZMod q)) = 0 := hmem
    have hcalc : dotProd (x 0) (Pi.single k (1 : ZMod q)) = x 0 k := by
      unfold dotProd
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [Pi.single_eq_of_ne hjk]
      · intro h
        exact absurd (Finset.mem_univ k) h
    rw [hcalc] at hval
    exact hk hval
  have hker_lt : Module.finrank (ZMod q) (LinearMap.ker φ) < t + 1 := by
    have hlt := Submodule.finrank_lt hker_ne_top
    rwa [Module.finrank_fin_fun] at hlt
  omega

/-! ### Helper Lemmas for Lemma 2.11 (`fwi_DStar_bound`) -/

section FwiBound

open Classical

/-- Subspace cardinality bound `|PG ∩ W| * q ≤ 2 * q ^ dim W` valid for all dimensions including `0`. -/
private lemma card_PG_mem_submodule_mul_le {t q : ℕ} [Fact q.Prime]
    (W : Submodule (ZMod q) (Vec t q)) :
    (Finset.univ.filter (fun y : PG t q => y.1 ∈ W)).card * q ≤
      2 * q ^ (Module.finrank (ZMod q) W) := by
  have hq : 2 ≤ q := (Fact.out : q.Prime).two_le
  have hsub := card_PG_mem_submodule W
  have hle :
      ((Finset.univ.filter (fun y : PG t q => y.1 ∈ W)).card * q) * (q - 1) ≤
        (2 * q ^ (Module.finrank (ZMod q) W)) * (q - 1) := by
    calc
      ((Finset.univ.filter (fun y : PG t q => y.1 ∈ W)).card * q) * (q - 1)
          = ((Finset.univ.filter (fun y : PG t q => y.1 ∈ W)).card * (q - 1)) * q := by ring
      _ = (q ^ (Module.finrank (ZMod q) W) - 1) * q := by rw [hsub]
      _ ≤ q ^ (Module.finrank (ZMod q) W) * q := Nat.mul_le_mul_right q (Nat.sub_le _ _)
      _ ≤ q ^ (Module.finrank (ZMod q) W) * (2 * (q - 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = (2 * q ^ (Module.finrank (ZMod q) W)) * (q - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hle (by omega)

/-- Orthogonal subspace bound: if `dim W ≤ t`, there are at most `2 * q^(t - dim W)` projective
points orthogonal to `W`. -/
private lemma card_PG_ortho_submodule_le {t q : ℕ} [Fact q.Prime]
    (W : Submodule (ZMod q) (Vec t q)) (hr : Module.finrank (ZMod q) W ≤ t) :
    (Finset.univ.filter (fun y : PG t q => ∀ w ∈ W, dotProd y.1 w = 0)).card ≤
      2 * q ^ (t - Module.finrank (ZMod q) W) := by
  have hq : 2 ≤ q := (Fact.out : q.Prime).two_le
  have hsub := card_PG_ortho_submodule W
  have hexp : t + 1 - Module.finrank (ZMod q) W = (t - Module.finrank (ZMod q) W) + 1 := by omega
  have hle :
      (Finset.univ.filter (fun y : PG t q => ∀ w ∈ W, dotProd y.1 w = 0)).card * (q - 1) ≤
        (2 * q ^ (t - Module.finrank (ZMod q) W)) * (q - 1) := by
    rw [hsub, hexp, pow_succ]
    calc
      q ^ (t - Module.finrank (ZMod q) W) * q - 1
          ≤ q ^ (t - Module.finrank (ZMod q) W) * q := Nat.sub_le _ _
      _ ≤ q ^ (t - Module.finrank (ZMod q) W) * (2 * (q - 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = (2 * q ^ (t - Module.finrank (ZMod q) W)) * (q - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hle (by omega)

/-- If `dim W = t + 1`, no projective point is orthogonal to all of `W`. -/
private lemma not_forall_ortho_of_finrank_eq {t q : ℕ} [Fact q.Prime]
    (W : Submodule (ZMod q) (Vec t q)) (hr : Module.finrank (ZMod q) W = t + 1)
    (a : PG t q) (ha : ∀ w ∈ W, dotProd a.1 w = 0) : False := by
  have hq : 2 ≤ q := (Fact.out : q.Prime).two_le
  have hsub := card_PG_ortho_submodule W
  rw [hr, Nat.sub_self, pow_zero, Nat.sub_self] at hsub
  have hcard0 : (Finset.univ.filter (fun y : PG t q => ∀ w ∈ W, dotProd y.1 w = 0)).card = 0 :=
    (mul_eq_zero.mp hsub).resolve_right (by omega)
  have hmem : a ∈ Finset.univ.filter (fun y : PG t q => ∀ w ∈ W, dotProd y.1 w = 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
  have hpos : 0 < (Finset.univ.filter (fun y : PG t q => ∀ w ∈ W, dotProd y.1 w = 0)).card :=
    Finset.card_pos.mpr ⟨a, hmem⟩
  omega

/-- Subspace `W^σ(y) = span { b_i | a_i ⊥ y }` associated with a tuple `σ` and point `y`. -/
private noncomputable def WSub {t q m : ℕ} [Fact q.Prime]
    (σ : Fin m → DStarVert t q) (y : PG t q) : Submodule (ZMod q) (Vec t q) :=
  Submodule.span (ZMod q) {v : Vec t q | ∃ i : Fin m, ortho (σ i).1.1 y ∧ v = (σ i).1.2.1}

/-- Dimension `r^σ(y) = dim W^σ(y)`. -/
private noncomputable def rankW {t q m : ℕ} [Fact q.Prime]
    (σ : Fin m → DStarVert t q) (y : PG t q) : ℕ :=
  Module.finrank (ZMod q) (WSub σ y)

private lemma rankW_le {t q m : ℕ} [Fact q.Prime]
    (σ : Fin m → DStarVert t q) (y : PG t q) : rankW σ y ≤ t + 1 := by
  have h := Submodule.finrank_le (WSub σ y)
  rwa [Module.finrank_fin_fun] at h

/-- If `v = (a, b)` extends `σ` to a forward-independent tuple, then `a ⊥ W^σ(b)`. -/
private lemma ortho_WSub_of_snoc {t q m : ℕ} [Fact q.Prime]
    {σ : Fin m → DStarVert t q} {v : DStarVert t q}
    (hvalid : IsForwardIndep (@DStarArc t q) (Fin.snoc σ v)) :
    ∀ w ∈ WSub σ v.1.2, dotProd v.1.1.1 w = 0 := by
  intro w hw
  refine Submodule.span_induction ?_ (dotProd_zero_right _) ?_ ?_ hw
  · rintro _ ⟨i, hortho, rfl⟩
    have hno := hvalid i.castSucc (Fin.last m) (Fin.castSucc_lt_last i)
    rw [Fin.snoc_castSucc, Fin.snoc_last] at hno
    by_contra hne
    exact hno ⟨hortho, hne⟩
  · intro x y _ _ hx hy
    rw [dotProd_add_right, hx, hy, add_zero]
  · intro c x _ hx
    rw [dotProd_smul_right, hx, mul_zero]

private lemma rankW_le_t_of_snoc {t q m : ℕ} [Fact q.Prime]
    {σ : Fin m → DStarVert t q} {v : DStarVert t q}
    (hvalid : IsForwardIndep (@DStarArc t q) (Fin.snoc σ v)) :
    rankW σ v.1.2 ≤ t := by
  have hle : rankW σ v.1.2 ≤ t + 1 := rankW_le σ v.1.2
  by_contra hgt
  have heq : rankW σ v.1.2 = t + 1 := by omega
  exact not_forall_ortho_of_finrank_eq (WSub σ v.1.2) heq v.1.1 (ortho_WSub_of_snoc hvalid)

/-- For fixed `b` with `rankW σ b ≤ t`, at most `2 * q^(t - rankW σ b)` vertices `(a, b)` extend `σ`. -/
private lemma card_ext_fixed_b_le {t q m : ℕ} [Fact q.Prime]
    (σ : Fin m → DStarVert t q) (b : PG t q) (hr : rankW σ b ≤ t) :
    (Finset.univ.filter (fun v : DStarVert t q =>
      v.1.2 = b ∧ IsForwardIndep (@DStarArc t q) (Fin.snoc σ v))).card ≤
      2 * q ^ (t - rankW σ b) := by
  calc
    (Finset.univ.filter (fun v : DStarVert t q =>
        v.1.2 = b ∧ IsForwardIndep (@DStarArc t q) (Fin.snoc σ v))).card
        ≤ (Finset.univ.filter (fun a : PG t q => ∀ w ∈ WSub σ b, dotProd a.1 w = 0)).card := by
          refine Finset.card_le_card_of_injOn (fun v => v.1.1) ?_ ?_
          · intro v hv
            rcases (Finset.mem_filter.mp hv).2 with ⟨hb, hval⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [← hb]
            exact ortho_WSub_of_snoc hval
          · intro v₁ hv₁ v₂ hv₂ heq
            have hb₁ : v₁.1.2 = b := (Finset.mem_filter.mp hv₁).2.1
            have hb₂ : v₂.1.2 = b := (Finset.mem_filter.mp hv₂).2.1
            exact Subtype.ext (Prod.ext heq (hb₁.trans hb₂.symm))
    _ ≤ 2 * q ^ (t - rankW σ b) := card_PG_ortho_submodule_le (WSub σ b) hr

private noncomputable def USet {t q m : ℕ} [Fact q.Prime]
    (σ : Fin m → DStarVert t q) (r : ℕ) : Finset (PG t q) :=
  Finset.univ.filter (fun y => rankW σ y ≤ r)

private noncomputable def ZSet {t q m : ℕ} [Fact q.Prime]
    (σ : Fin m → DStarVert t q) (r : ℕ) : Finset (PG t q) :=
  Finset.univ.filter (fun y => rankW σ y = r)

private noncomputable def bestEll {t q m : ℕ} [Fact q.Prime]
    (σ : Fin m → DStarVert t q) (r : ℕ) : ℕ :=
  (Finset.exists_max_image (Finset.range (r + 1)) (fun j => (ZSet σ j).card)
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero r))).choose

private lemma bestEll_le {t q m : ℕ} [Fact q.Prime]
    (σ : Fin m → DStarVert t q) (r : ℕ) : bestEll σ r ≤ r := by
  have hmem := (Finset.exists_max_image (Finset.range (r + 1)) (fun j => (ZSet σ j).card)
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero r))).choose_spec.1
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem)

private lemma card_ZSet_le_bestEll {t q m : ℕ} [Fact q.Prime]
    (σ : Fin m → DStarVert t q) (r j : ℕ) (hj : j ≤ r) :
    (ZSet σ j).card ≤ (ZSet σ (bestEll σ r)).card := by
  have hmax := (Finset.exists_max_image (Finset.range (r + 1)) (fun k => (ZSet σ k).card)
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero r))).choose_spec.2
  exact hmax j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

private lemma card_USet_le_mul_ZSet_bestEll {t q m : ℕ} [Fact q.Prime]
    (σ : Fin m → DStarVert t q) (r : ℕ) :
    (USet σ r).card ≤ (r + 1) * (ZSet σ (bestEll σ r)).card := by
  have hbi : USet σ r = (Finset.range (r + 1)).biUnion (fun j => ZSet σ j) := by
    ext y
    simp only [USet, ZSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range]
    constructor
    · intro hle
      exact ⟨rankW σ y, Nat.lt_succ_of_le hle, rfl⟩
    · rintro ⟨j, hj, hEq⟩
      omega
  rw [hbi]
  calc
    ((Finset.range (r + 1)).biUnion (fun j => ZSet σ j)).card
        ≤ ∑ j ∈ Finset.range (r + 1), (ZSet σ j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.range (r + 1), (ZSet σ (bestEll σ r)).card :=
        Finset.sum_le_sum fun j hj => card_ZSet_le_bestEll σ r j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    _ = (r + 1) * (ZSet σ (bestEll σ r)).card := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Popularity condition on `b` with respect to `σ` and level `r`. -/
private def IsPopular {t q m : ℕ} [Fact q.Prime]
    (σ : Fin m → DStarVert t q) (r : ℕ) (b : PG t q) : Prop :=
  (ZSet σ (bestEll σ r)).card ≤
    16 * q * ((ZSet σ (bestEll σ r)).filter (fun y => b.1 ∈ WSub σ y)).card

/-- Poorness condition on `a` with respect to `σ` and level `r`. -/
private def IsPoor {t q m : ℕ} [Fact q.Prime]
    (σ : Fin m → DStarVert t q) (r : ℕ) (a : PG t q) : Prop :=
  8 * q * ((ZSet σ (bestEll σ r)).filter (fun y => ortho a y)).card ≤
    (ZSet σ (bestEll σ r)).card

/-- Marking predicate for step `v = (a, b)` after tuple `σ`. -/
private def DStarMarked {t q : ℕ} [Fact q.Prime]
    (m : ℕ) (σ : Fin m → DStarVert t q) (v : DStarVert t q) : Prop :=
  rankW σ v.1.2 ≤ t ∧
    (IsPopular σ (rankW σ v.1.2) v.1.2 ∨ IsPoor σ (rankW σ v.1.2) v.1.1)

/-- At level `r ≤ t`, at most `32 * q^(bestEll σ r)` points `b ∈ Z_r` are popular. -/
private lemma card_popular_le {t q m : ℕ} [Fact q.Prime]
    (σ : Fin m → DStarVert t q) (r : ℕ) :
    ((ZSet σ r).filter (fun b => IsPopular σ r b)).card ≤ 32 * q ^ (bestEll σ r) := by
  let ℓ := bestEll σ r
  let Pop := (ZSet σ r).filter (fun b => IsPopular σ r b)
  by_cases hZ : (ZSet σ ℓ).card = 0
  · have hZr : (ZSet σ r).card = 0 :=
      Nat.eq_zero_of_le_zero (hZ ▸ card_ZSet_le_bestEll σ r r le_rfl)
    have hPop : Pop.card ≤ (ZSet σ r).card := Finset.card_filter_le _ _
    have hPop0 : Pop.card = 0 := by omega
    rw [hPop0]
    exact Nat.zero_le _
  · have hZpos : 0 < (ZSet σ ℓ).card := Nat.pos_of_ne_zero hZ
    have hdouble :
        Pop.card * (ZSet σ ℓ).card ≤ (32 * q ^ ℓ) * (ZSet σ ℓ).card := by
      have h1 : Pop.card * (ZSet σ ℓ).card ≤
          16 * q * ∑ b ∈ Pop, ((ZSet σ ℓ).filter (fun y => b.1 ∈ WSub σ y)).card := by
        rw [Finset.mul_sum]
        calc
          Pop.card * (ZSet σ ℓ).card = ∑ _b ∈ Pop, (ZSet σ ℓ).card := by
            rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ b ∈ Pop, 16 * q * ((ZSet σ ℓ).filter (fun y => b.1 ∈ WSub σ y)).card := by
            refine Finset.sum_le_sum fun b hb => (Finset.mem_filter.mp hb).2
      have hswap :
          ∑ b ∈ Pop, ((ZSet σ ℓ).filter (fun y => b.1 ∈ WSub σ y)).card =
            ∑ y ∈ ZSet σ ℓ, (Pop.filter (fun b => b.1 ∈ WSub σ y)).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      have h2 :
          16 * q * ∑ y ∈ ZSet σ ℓ, (Pop.filter (fun b => b.1 ∈ WSub σ y)).card ≤
            (32 * q ^ ℓ) * (ZSet σ ℓ).card := by
        calc
          16 * q * ∑ y ∈ ZSet σ ℓ, (Pop.filter (fun b => b.1 ∈ WSub σ y)).card
              = 16 * ∑ y ∈ ZSet σ ℓ, (Pop.filter (fun b => b.1 ∈ WSub σ y)).card * q := by
                rw [mul_assoc, Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl fun y _ => mul_comm _ _
          _ ≤ 16 * ∑ y ∈ ZSet σ ℓ,
                (Finset.univ.filter (fun b : PG t q => b.1 ∈ WSub σ y)).card * q := by
                refine Nat.mul_le_mul_left 16 (Finset.sum_le_sum fun y _ => ?_)
                refine Nat.mul_le_mul_right q (Finset.card_le_card fun b hb => ?_)
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2⟩
          _ ≤ 16 * ∑ _y ∈ ZSet σ ℓ, (2 * q ^ ℓ) := by
                refine Nat.mul_le_mul_left 16 (Finset.sum_le_sum fun y hy => ?_)
                have hrk : Module.finrank (ZMod q) (WSub σ y) = ℓ := (Finset.mem_filter.mp hy).2
                simpa [hrk] using card_PG_mem_submodule_mul_le (WSub σ y)
          _ = (32 * q ^ ℓ) * (ZSet σ ℓ).card := by
                rw [Finset.sum_const, smul_eq_mul]
                ring
      rw [hswap] at h1
      exact le_trans h1 h2
    exact Nat.le_of_mul_le_mul_right hdouble hZpos

/-- At level `r ≤ t`, at most `64 * q^t` valid extensions `(a, b)` have `rankW σ b = r` and `b` popular. -/
private lemma card_popular_children_level_le {t q m : ℕ} [Fact q.Prime]
    (σ : Fin m → DStarVert t q) (r : ℕ) (hr : r ≤ t) :
    (Finset.univ.filter (fun v : DStarVert t q =>
      rankW σ v.1.2 = r ∧ IsPopular σ r v.1.2 ∧
        IsForwardIndep (@DStarArc t q) (Fin.snoc σ v))).card ≤ 64 * q ^ t := by
  have hq : 2 ≤ q := (Fact.out : q.Prime).two_le
  let Pop := (ZSet σ r).filter (fun b => IsPopular σ r b)
  let Fiber : PG t q → Finset (DStarVert t q) := fun b =>
    Finset.univ.filter (fun v : DStarVert t q =>
      v.1.2 = b ∧ IsForwardIndep (@DStarArc t q) (Fin.snoc σ v))
  have hle_sigma :
      (Finset.univ.filter (fun v : DStarVert t q =>
        rankW σ v.1.2 = r ∧ IsPopular σ r v.1.2 ∧
          IsForwardIndep (@DStarArc t q) (Fin.snoc σ v))).card ≤ (Pop.sigma Fiber).card := by
    refine Finset.card_le_card_of_injOn (fun v => (⟨v.1.2, v⟩ : Σ _ : PG t q, DStarVert t q)) ?_ ?_
    · intro v hv
      rcases (Finset.mem_filter.mp hv).2 with ⟨hrv, hpop, hval⟩
      refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrv⟩, hpop⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hval⟩
    · intro v₁ _ v₂ _ heq
      simpa using congrArg Sigma.snd heq
  rw [Finset.card_sigma] at hle_sigma
  have hfib : ∀ b ∈ Pop, (Fiber b).card ≤ 2 * q ^ (t - r) := by
    intro b hb
    have hrb : rankW σ b = r := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
    simpa [Fiber, hrb] using card_ext_fixed_b_le σ b (hrb ▸ hr)
  have hℓ : bestEll σ r ≤ r := bestEll_le σ r
  calc
    (Finset.univ.filter (fun v : DStarVert t q =>
        rankW σ v.1.2 = r ∧ IsPopular σ r v.1.2 ∧
          IsForwardIndep (@DStarArc t q) (Fin.snoc σ v))).card
        ≤ ∑ b ∈ Pop, (Fiber b).card := hle_sigma
    _ ≤ ∑ _b ∈ Pop, (2 * q ^ (t - r)) := Finset.sum_le_sum hfib
    _ = Pop.card * (2 * q ^ (t - r)) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (32 * q ^ (bestEll σ r)) * (2 * q ^ (t - r)) := Nat.mul_le_mul_right _ (card_popular_le σ r)
    _ = 64 * q ^ (bestEll σ r + (t - r)) := by rw [pow_add]; ring
    _ ≤ 64 * q ^ t := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_right (by omega) (by omega))

/-- At level `r ≤ t`, at most `21 * q^t` vertices `(a, b) ∈ D*(t, q)` have `rankW σ b = r` and `a` poor. -/
private lemma card_poor_children_level_le {t q m : ℕ} [Fact q.Prime] (ht : 1 ≤ t)
    (σ : Fin m → DStarVert t q) (r : ℕ) :
    (Finset.univ.filter (fun v : DStarVert t q =>
      rankW σ v.1.2 = r ∧ IsPoor σ r v.1.1)).card ≤ 21 * q ^ t := by
  have hq : 2 ≤ q := (Fact.out : q.Prime).two_le
  have hqR : (0 : ℝ) < (q : ℝ) := by positivity
  let ℓ := bestEll σ r
  let P : Finset (PG t q) := Finset.univ.filter (fun a : PG t q => IsPoor σ r a)
  -- First, inject into orthogonal pairs between `P` and `ZSet σ r`.
  have hcard_le_edges :
      (Finset.univ.filter (fun v : DStarVert t q =>
        rankW σ v.1.2 = r ∧ IsPoor σ r v.1.1)).card ≤ orthoEdges P (ZSet σ r) := by
    have hedges_eq :
        orthoEdges P (ZSet σ r) =
          (P.sigma (fun a => (ZSet σ r).filter (fun b => ortho a b))).card := by
      rw [Finset.card_sigma, orthoEdges]
    rw [hedges_eq]
    refine Finset.card_le_card_of_injOn (fun v => (⟨v.1.1, v.1.2⟩ : Σ _ : PG t q, PG t q)) ?_ ?_
    · intro v hv
      rcases (Finset.mem_filter.mp hv).2 with ⟨hrv, hpoor⟩
      refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpoor⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrv⟩, v.2⟩
    · intro v₁ _ v₂ _ heq
      have h1 : v₁.1.1 = v₂.1.1 := congrArg Sigma.fst heq
      have h2 : v₁.1.2 = v₂.1.2 := by simpa using congrArg Sigma.snd heq
      exact Subtype.ext (Prod.ext h1 h2)
  -- Ratio bounds on `pgDeg t q / pgCard t q`.
  have hpgCard := pgCard_bounds (t := t) hq
  have hpgDeg := pgDeg_bounds ht hq
  have hqt_eq : (q : ℝ) ^ t = (q : ℝ) * (q : ℝ) ^ (t - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel ht, pow_succ']
  have hpgCard_pos : (0 : ℝ) < (pgCard t q : ℝ) := by
    have : 1 ≤ pgCard t q := le_trans (Nat.one_le_pow t q (by omega)) hpgCard.1
    exact_mod_cast (by omega : 0 < pgCard t q)
  have hratio_lo : (1 : ℝ) / (2 * (q : ℝ)) ≤ (pgDeg t q : ℝ) / (pgCard t q : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hpgCard_pos]
    have h1 : ((q : ℝ) ^ (t - 1)) ≤ (pgDeg t q : ℝ) := by exact_mod_cast hpgDeg.1
    have h2 : (pgCard t q : ℝ) ≤ 2 * (q : ℝ) ^ t := by exact_mod_cast hpgCard.2
    calc
      1 * (pgCard t q : ℝ) ≤ 2 * (q : ℝ) ^ t := by linarith
      _ = 2 * (q : ℝ) * (q : ℝ) ^ (t - 1) := by rw [hqt_eq]; ring
      _ ≤ (pgDeg t q : ℝ) * (2 * (q : ℝ)) := by nlinarith
  have hratio_hi : (pgDeg t q : ℝ) / (pgCard t q : ℝ) ≤ 2 / (q : ℝ) := by
    rw [div_le_div_iff₀ hpgCard_pos hqR]
    have h1 : (pgDeg t q : ℝ) ≤ 2 * (q : ℝ) ^ (t - 1) := by exact_mod_cast hpgDeg.2
    have h2 : (q : ℝ) ^ t ≤ (pgCard t q : ℝ) := by exact_mod_cast hpgCard.1
    calc
      (pgDeg t q : ℝ) * (q : ℝ) ≤ (2 * (q : ℝ) ^ (t - 1)) * (q : ℝ) := by nlinarith
      _ = 2 * (q : ℝ) ^ t := by rw [hqt_eq]; ring
      _ ≤ 2 * (pgCard t q : ℝ) := by linarith
  -- Upper bound `orthoEdges P (ZSet σ ℓ) ≤ |P| * |Z_ℓ| / (8 * q)` from poorness.
  have hedges_ell_nat : 8 * q * orthoEdges P (ZSet σ ℓ) ≤ P.card * (ZSet σ ℓ).card := by
    unfold orthoEdges
    rw [Finset.mul_sum]
    calc
      ∑ a ∈ P, 8 * q * ((ZSet σ ℓ).filter (fun b => ortho a b)).card
          ≤ ∑ _a ∈ P, (ZSet σ ℓ).card := by
            refine Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp ha).2
      _ = P.card * (ZSet σ ℓ).card := by rw [Finset.sum_const, smul_eq_mul]
  have hedges_ell_R :
      (orthoEdges P (ZSet σ ℓ) : ℝ) ≤ (P.card : ℝ) * ((ZSet σ ℓ).card : ℝ) / (8 * (q : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hcast : (8 : ℝ) * (q : ℝ) * (orthoEdges P (ZSet σ ℓ) : ℝ) ≤
        (P.card : ℝ) * ((ZSet σ ℓ).card : ℝ) := by exact_mod_cast hedges_ell_nat
    linarith
  -- First expander mixing application on `(P, ZSet σ ℓ)`.
  have heml1 := expander_mixing_polarity ht P (ZSet σ ℓ)
  have heml1_lo :
      ((pgDeg t q : ℝ) / (pgCard t q : ℝ)) * (P.card : ℝ) * ((ZSet σ ℓ).card : ℝ) -
        Real.sqrt ((q : ℝ) ^ (t - 1)) * Real.sqrt ((P.card : ℝ) * ((ZSet σ ℓ).card : ℝ)) ≤
        (orthoEdges P (ZSet σ ℓ) : ℝ) := by
    linarith [(abs_le.mp heml1).1]
  set x : ℝ := Real.sqrt ((P.card : ℝ) * ((ZSet σ ℓ).card : ℝ))
  have hx_nonneg : 0 ≤ x := Real.sqrt_nonneg _
  have hx_sq : x ^ 2 = (P.card : ℝ) * ((ZSet σ ℓ).card : ℝ) := Real.sq_sqrt (by positivity)
  have hx_bound : x ≤ 3 * (q : ℝ) * Real.sqrt ((q : ℝ) ^ (t - 1)) := by
    by_cases hx0 : x = 0
    · rw [hx0]; positivity
    · have hx_pos : 0 < x := lt_of_le_of_ne hx_nonneg (Ne.symm hx0)
      have hmul_lo : (1 / (2 * (q : ℝ))) * x ^ 2 ≤
          ((pgDeg t q : ℝ) / (pgCard t q : ℝ)) * (P.card : ℝ) * ((ZSet σ ℓ).card : ℝ) := by
        rw [hx_sq, mul_assoc]
        exact mul_le_mul_of_nonneg_right hratio_lo (by positivity)
      have hquad : (3 / (8 * (q : ℝ))) * x ^ 2 ≤ Real.sqrt ((q : ℝ) ^ (t - 1)) * x := by
        rw [hx_sq] at hmul_lo ⊢
        have hdiff : (3 / (8 * (q : ℝ))) * ((P.card : ℝ) * ((ZSet σ ℓ).card : ℝ)) =
            (1 / (2 * (q : ℝ))) * ((P.card : ℝ) * ((ZSet σ ℓ).card : ℝ)) -
              (P.card : ℝ) * ((ZSet σ ℓ).card : ℝ) / (8 * (q : ℝ)) := by ring
        linarith
      have hlin : (3 / (8 * (q : ℝ))) * x ≤ Real.sqrt ((q : ℝ) ^ (t - 1)) := by
        nlinarith
      have hmulq : (3 : ℝ) * x ≤ 8 * (q : ℝ) * Real.sqrt ((q : ℝ) ^ (t - 1)) := by
        have hstep : (3 / (8 * (q : ℝ))) * x * (8 * (q : ℝ)) ≤
            Real.sqrt ((q : ℝ) ^ (t - 1)) * (8 * (q : ℝ)) :=
          mul_le_mul_of_nonneg_right hlin (by positivity)
        have hcancel : (3 / (8 * (q : ℝ))) * x * (8 * (q : ℝ)) = 3 * x := by
          field_simp [ne_of_gt hqR]
        linarith
      have hsqrt_nonneg : 0 ≤ Real.sqrt ((q : ℝ) ^ (t - 1)) := Real.sqrt_nonneg _
      nlinarith
  have hprod_ell : (P.card : ℝ) * ((ZSet σ ℓ).card : ℝ) ≤ 9 * (q : ℝ) ^ (t + 1) := by
    rw [← hx_sq]
    calc
      x ^ 2 ≤ (3 * (q : ℝ) * Real.sqrt ((q : ℝ) ^ (t - 1))) ^ 2 :=
        pow_le_pow_left₀ hx_nonneg hx_bound 2
      _ = 9 * (q : ℝ) ^ 2 * (Real.sqrt ((q : ℝ) ^ (t - 1))) ^ 2 := by ring
      _ = 9 * (q : ℝ) ^ 2 * (q : ℝ) ^ (t - 1) := by rw [Real.sq_sqrt (by positivity)]
      _ = 9 * (q : ℝ) ^ (t + 1) := by
        have hpow : (q : ℝ) ^ (t + 1) = (q : ℝ) ^ 2 * (q : ℝ) ^ (t - 1) := by
          rw [pow_succ, hqt_eq]; ring
        rw [hpow]; ring
  -- Since `|Z_r| ≤ |Z_ℓ|`, apply expander mixing a second time on `(P, ZSet σ r)`.
  have hZr_le : ((ZSet σ r).card : ℝ) ≤ ((ZSet σ ℓ).card : ℝ) := by
    exact_mod_cast card_ZSet_le_bestEll σ r r le_rfl
  have hprod_r : (P.card : ℝ) * ((ZSet σ r).card : ℝ) ≤ 9 * (q : ℝ) ^ (t + 1) :=
    le_trans (mul_le_mul_of_nonneg_left hZr_le (Nat.cast_nonneg _)) hprod_ell
  have hsqrt_r :
      Real.sqrt ((P.card : ℝ) * ((ZSet σ r).card : ℝ)) ≤
        3 * (q : ℝ) * Real.sqrt ((q : ℝ) ^ (t - 1)) := by
    calc
      Real.sqrt ((P.card : ℝ) * ((ZSet σ r).card : ℝ))
          ≤ Real.sqrt ((P.card : ℝ) * ((ZSet σ ℓ).card : ℝ)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hZr_le (Nat.cast_nonneg _))
      _ = x := rfl
      _ ≤ 3 * (q : ℝ) * Real.sqrt ((q : ℝ) ^ (t - 1)) := hx_bound
  have heml2 := expander_mixing_polarity ht P (ZSet σ r)
  have heml2_hi :
      (orthoEdges P (ZSet σ r) : ℝ) ≤
        ((pgDeg t q : ℝ) / (pgCard t q : ℝ)) * (P.card : ℝ) * ((ZSet σ r).card : ℝ) +
          Real.sqrt ((q : ℝ) ^ (t - 1)) * Real.sqrt ((P.card : ℝ) * ((ZSet σ r).card : ℝ)) := by
    linarith [(abs_le.mp heml2).2]
  have hterm1 :
      ((pgDeg t q : ℝ) / (pgCard t q : ℝ)) * (P.card : ℝ) * ((ZSet σ r).card : ℝ) ≤
        18 * (q : ℝ) ^ t := by
    calc
      ((pgDeg t q : ℝ) / (pgCard t q : ℝ)) * (P.card : ℝ) * ((ZSet σ r).card : ℝ)
          = ((pgDeg t q : ℝ) / (pgCard t q : ℝ)) * ((P.card : ℝ) * ((ZSet σ r).card : ℝ)) := by ring
      _ ≤ (2 / (q : ℝ)) * (9 * (q : ℝ) ^ (t + 1)) :=
            mul_le_mul hratio_hi hprod_r (by positivity) (by positivity)
      _ = 18 * (q : ℝ) ^ t := by
            rw [pow_succ]
            field_simp [ne_of_gt hqR]
            ring
  have hterm2 :
      Real.sqrt ((q : ℝ) ^ (t - 1)) * Real.sqrt ((P.card : ℝ) * ((ZSet σ r).card : ℝ)) ≤
        3 * (q : ℝ) ^ t := by
    calc
      Real.sqrt ((q : ℝ) ^ (t - 1)) * Real.sqrt ((P.card : ℝ) * ((ZSet σ r).card : ℝ))
          ≤ Real.sqrt ((q : ℝ) ^ (t - 1)) * (3 * (q : ℝ) * Real.sqrt ((q : ℝ) ^ (t - 1))) :=
            mul_le_mul_of_nonneg_left hsqrt_r (Real.sqrt_nonneg _)
      _ = 3 * (q : ℝ) * (Real.sqrt ((q : ℝ) ^ (t - 1)) * Real.sqrt ((q : ℝ) ^ (t - 1))) := by ring
      _ = 3 * (q : ℝ) * (q : ℝ) ^ (t - 1) := by rw [Real.mul_self_sqrt (by positivity)]
      _ = 3 * (q : ℝ) ^ t := by rw [hqt_eq]; ring
  have hedges_bound_R : (orthoEdges P (ZSet σ r) : ℝ) ≤ ((21 * q ^ t : ℕ) : ℝ) := by
    push_cast
    linarith
  have hedges_bound : orthoEdges P (ZSet σ r) ≤ 21 * q ^ t := by exact_mod_cast hedges_bound_R
  exact le_trans hcard_le_edges hedges_bound

/-- Every forward-independent tuple `σ` has at most `(t + 1) * 85 * q^t` marked valid extensions. -/
private lemma card_marked_children_le {t q m : ℕ} [Fact q.Prime] (ht : 1 ≤ t)
    (σ : Fin m → DStarVert t q) :
    (Finset.univ.filter (fun v : DStarVert t q =>
      IsForwardIndep (@DStarArc t q) (Fin.snoc σ v) ∧ DStarMarked m σ v)).card ≤
      (t + 1) * 85 * q ^ t := by
  let S := Finset.univ.filter (fun v : DStarVert t q =>
    IsForwardIndep (@DStarArc t q) (Fin.snoc σ v) ∧ DStarMarked m σ v)
  let PopLvl : ℕ → Finset (DStarVert t q) := fun r =>
    Finset.univ.filter (fun v : DStarVert t q =>
      rankW σ v.1.2 = r ∧ IsPopular σ r v.1.2 ∧
        IsForwardIndep (@DStarArc t q) (Fin.snoc σ v))
  let PoorLvl : ℕ → Finset (DStarVert t q) := fun r =>
    Finset.univ.filter (fun v : DStarVert t q =>
      rankW σ v.1.2 = r ∧ IsPoor σ r v.1.1)
  have hsub : S ⊆ (Finset.range (t + 1)).biUnion (fun r => PopLvl r ∪ PoorLvl r) := by
    intro v hv
    rcases (Finset.mem_filter.mp hv).2 with ⟨hval, hr, hpop_or_poor⟩
    refine Finset.mem_biUnion.mpr ⟨rankW σ v.1.2, Finset.mem_range.mpr (Nat.lt_succ_of_le hr), ?_⟩
    rcases hpop_or_poor with hpop | hpoor
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hpop, hval⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hpoor⟩)
  calc
    S.card ≤ ((Finset.range (t + 1)).biUnion (fun r => PopLvl r ∪ PoorLvl r)).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ r ∈ Finset.range (t + 1), (PopLvl r ∪ PoorLvl r).card := Finset.card_biUnion_le
    _ ≤ ∑ r ∈ Finset.range (t + 1), ((PopLvl r).card + (PoorLvl r).card) :=
      Finset.sum_le_sum fun r _ => Finset.card_union_le _ _
    _ ≤ ∑ _r ∈ Finset.range (t + 1), (64 * q ^ t + 21 * q ^ t) := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hrt : r ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      exact Nat.add_le_add (card_popular_children_level_le σ r hrt)
        (card_poor_children_level_le ht σ r)
    _ = (t + 1) * 85 * q ^ t := by
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      ring

/-- Extending `σ` by any vertex `v` can only enlarge `W^σ(y)`, hence can only shrink `U_j^σ`. -/
private lemma WSub_le_snoc {t q m : ℕ} [Fact q.Prime]
    (σ : Fin m → DStarVert t q) (v : DStarVert t q) (y : PG t q) :
    WSub σ y ≤ WSub (Fin.snoc σ v) y := by
  refine Submodule.span_mono ?_
  rintro w ⟨i, hortho, rfl⟩
  refine ⟨i.castSucc, ?_, ?_⟩
  · simpa [Fin.snoc_castSucc] using hortho
  · simp [Fin.snoc_castSucc]

private lemma USet_snoc_subset {t q m : ℕ} [Fact q.Prime]
    (σ : Fin m → DStarVert t q) (v : DStarVert t q) (j : ℕ) :
    USet (Fin.snoc σ v) j ⊆ USet σ j := by
  intro y hy
  have hle : rankW (Fin.snoc σ v) y ≤ j := (Finset.mem_filter.mp hy).2
  have hmono : rankW σ y ≤ rankW (Fin.snoc σ v) y := Submodule.finrank_mono (WSub_le_snoc σ v y)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hmono hle⟩

/-- Unmarked progress lemma: if `v` extends `σ` and is unmarked, then for `ℓ = bestEll σ (rankW σ v.1.2)`
we have `|U_ℓ^σ| ≥ 1` and `|U_ℓ^{snoc σ v}| ≤ (1 - 1 / (16 * (t + 1) * q)) * |U_ℓ^σ|`. -/
private lemma unmarked_step_shrink {t q m : ℕ} [Fact q.Prime]
    {σ : Fin m → DStarVert t q} {v : DStarVert t q}
    (hvalid : IsForwardIndep (@DStarArc t q) (Fin.snoc σ v))
    (hunm : ¬ DStarMarked m σ v) :
    let ℓ := bestEll σ (rankW σ v.1.2)
    1 ≤ (USet σ ℓ).card ∧
      ((USet (Fin.snoc σ v) ℓ).card : ℝ) ≤
        (1 - 1 / (16 * ((t + 1 : ℕ) : ℝ) * (q : ℝ))) * ((USet σ ℓ).card : ℝ) := by
  have hq : 2 ≤ q := (Fact.out : q.Prime).two_le
  set a := v.1.1
  set b := v.1.2
  set r := rankW σ b
  set ℓ := bestEll σ r
  have hr : r ≤ t := rankW_le_t_of_snoc hvalid
  have hℓr : ℓ ≤ r := bestEll_le σ r
  have hnot_pop : ¬ IsPopular σ r b := fun h => hunm ⟨hr, Or.inl h⟩
  have hnot_poor : ¬ IsPoor σ r a := fun h => hunm ⟨hr, Or.inr h⟩
  have hnot_pop' : 16 * q * ((ZSet σ ℓ).filter (fun y => b.1 ∈ WSub σ y)).card < (ZSet σ ℓ).card := by
    unfold IsPopular at hnot_pop
    push Not at hnot_pop
    exact hnot_pop
  have hnot_poor' : (ZSet σ ℓ).card < 8 * q * ((ZSet σ ℓ).filter (fun y => ortho a y)).card := by
    unfold IsPoor at hnot_poor
    push Not at hnot_poor
    exact hnot_poor
  -- First, `|U_ℓ^σ| ≥ |Z_ℓ^σ| ≥ 1`.
  have hb_mem_Ur : b ∈ USet σ r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  have hUr_pos : 1 ≤ (USet σ r).card := Finset.card_pos.mpr ⟨b, hb_mem_Ur⟩
  have hUr_le : (USet σ r).card ≤ (r + 1) * (ZSet σ ℓ).card := card_USet_le_mul_ZSet_bestEll σ r
  have hZℓ_pos : 1 ≤ (ZSet σ ℓ).card := by
    by_contra h0
    have hZ0 : (ZSet σ ℓ).card = 0 := by omega
    rw [hZ0, mul_zero] at hUr_le
    omega
  have hZℓ_sub_Uℓ : ZSet σ ℓ ⊆ USet σ ℓ := by
    intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_eq (Finset.mem_filter.mp hy).2⟩
  have hUℓ_pos : 1 ≤ (USet σ ℓ).card := le_trans hZℓ_pos (Finset.card_le_card hZℓ_sub_Uℓ)
  -- Next, count `Good = { y ∈ Z_ℓ | ortho a y ∧ b ∉ W^σ(y) }`.
  let Good := (ZSet σ ℓ).filter (fun y => ortho a y ∧ b.1 ∉ WSub σ y)
  have hcover :
      (ZSet σ ℓ).filter (fun y => ortho a y) ⊆
        Good ∪ (ZSet σ ℓ).filter (fun y => b.1 ∈ WSub σ y) := by
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyZ, hortho⟩
    by_cases hmem : b.1 ∈ WSub σ y
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyZ, hmem⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyZ, hortho, hmem⟩)
  have hcard_cover :
      ((ZSet σ ℓ).filter (fun y => ortho a y)).card ≤
        Good.card + ((ZSet σ ℓ).filter (fun y => b.1 ∈ WSub σ y)).card :=
    le_trans (Finset.card_le_card hcover) (Finset.card_union_le _ _)
  have hGood_lower : (ZSet σ ℓ).card ≤ 16 * q * Good.card := by
    have h1 : 2 * (ZSet σ ℓ).card < 16 * q * ((ZSet σ ℓ).filter (fun y => ortho a y)).card := by
      calc
        2 * (ZSet σ ℓ).card < 2 * (8 * q * ((ZSet σ ℓ).filter (fun y => ortho a y)).card) :=
          Nat.mul_lt_mul_of_pos_left hnot_poor' (by norm_num)
        _ = 16 * q * ((ZSet σ ℓ).filter (fun y => ortho a y)).card := by ring
    have h2 : 16 * q * ((ZSet σ ℓ).filter (fun y => ortho a y)).card ≤
        16 * q * Good.card + 16 * q * ((ZSet σ ℓ).filter (fun y => b.1 ∈ WSub σ y)).card := by
      calc
        16 * q * ((ZSet σ ℓ).filter (fun y => ortho a y)).card
            ≤ 16 * q * (Good.card + ((ZSet σ ℓ).filter (fun y => b.1 ∈ WSub σ y)).card) :=
              Nat.mul_le_mul_left _ hcard_cover
        _ = 16 * q * Good.card + 16 * q * ((ZSet σ ℓ).filter (fun y => b.1 ∈ WSub σ y)).card :=
              Nat.mul_add _ _ _
    omega
  -- Every `y ∈ Good` has strictly larger `rankW` after appending `v`, so `y ∉ USet (snoc σ v) ℓ`.
  have hGood_sub_Uℓ : Good ⊆ USet σ ℓ := (Finset.filter_subset _ _).trans hZℓ_sub_Uℓ
  have hdisj : Disjoint Good (USet (Fin.snoc σ v) ℓ) := by
    rw [Finset.disjoint_left]
    intro y hyG hyU'
    rcases Finset.mem_filter.mp hyG with ⟨hyZ, hortho, hnotmem⟩
    have hrk_eq : rankW σ y = ℓ := (Finset.mem_filter.mp hyZ).2
    have hrk_le' : rankW (Fin.snoc σ v) y ≤ ℓ := (Finset.mem_filter.mp hyU').2
    have hb_in' : b.1 ∈ WSub (Fin.snoc σ v) y := by
      refine Submodule.subset_span ⟨Fin.last m, ?_, ?_⟩
      · simpa [a, Fin.snoc_last] using hortho
      · simp [b, Fin.snoc_last]
    have hlt_sub : WSub σ y < WSub (Fin.snoc σ v) y :=
      lt_of_le_of_ne (WSub_le_snoc σ v y) fun heq => hnotmem (heq ▸ hb_in')
    have hlt_rank : rankW σ y < rankW (Fin.snoc σ v) y :=
      Submodule.finrank_lt_finrank_of_lt hlt_sub
    omega
  have hsum_card : (USet (Fin.snoc σ v) ℓ).card + Good.card ≤ (USet σ ℓ).card := by
    rw [add_comm, ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hGood_sub_Uℓ (USet_snoc_subset σ v ℓ))
  -- Combine `|U_ℓ^σ| ≤ |U_r^σ| ≤ (t + 1) * |Z_ℓ^σ| ≤ 16 * (t + 1) * q * |Good|`.
  have hUℓ_le_Ur : (USet σ ℓ).card ≤ (USet σ r).card := by
    refine Finset.card_le_card fun y hy => ?_
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hy).2 hℓr⟩
  have hUℓ_le_Good : (USet σ ℓ).card ≤ 16 * (t + 1) * q * Good.card := by
    calc
      (USet σ ℓ).card ≤ (USet σ r).card := hUℓ_le_Ur
      _ ≤ (r + 1) * (ZSet σ ℓ).card := hUr_le
      _ ≤ (t + 1) * (ZSet σ ℓ).card := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (t + 1) * (16 * q * Good.card) := Nat.mul_le_mul_left _ hGood_lower
      _ = 16 * (t + 1) * q * Good.card := by ring
  refine ⟨hUℓ_pos, ?_⟩
  have hsumR : ((USet (Fin.snoc σ v) ℓ).card : ℝ) + (Good.card : ℝ) ≤ ((USet σ ℓ).card : ℝ) := by
    exact_mod_cast hsum_card
  have hGoodR : ((USet σ ℓ).card : ℝ) / (16 * ((t + 1 : ℕ) : ℝ) * (q : ℝ)) ≤ (Good.card : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hcast : ((USet σ ℓ).card : ℝ) ≤ 16 * ((t + 1 : ℕ) : ℝ) * (q : ℝ) * (Good.card : ℝ) := by
      exact_mod_cast hUℓ_le_Good
    linarith
  have hrew : (1 - 1 / (16 * ((t + 1 : ℕ) : ℝ) * (q : ℝ))) * ((USet σ ℓ).card : ℝ) =
      ((USet σ ℓ).card : ℝ) - ((USet σ ℓ).card : ℝ) / (16 * ((t + 1 : ℕ) : ℝ) * (q : ℝ)) := by
    ring
  rw [hrew]
  linarith

private lemma pref_succ_eq_snoc {V : Type*} {m : ℕ} (σ : Fin m → V) (k : ℕ) (hk : k < m) :
    (fun j : Fin (k + 1) => σ ⟨j.1, by omega⟩) =
      Fin.snoc (fun j : Fin k => σ ⟨j.1, by omega⟩) (σ ⟨k, hk⟩) := by
  ext j
  refine Fin.lastCases ?_ ?_ j
  · simp
  · intro i
    simp [Fin.snoc_castSucc]

private lemma isForwardIndep_pref {V : Type*} {R : V → V → Prop} {m : ℕ}
    {σ : Fin m → V} (hσ : IsForwardIndep R σ) (k : ℕ) (hk : k ≤ m) :
    IsForwardIndep R (fun j : Fin k => σ ⟨j.1, lt_of_lt_of_le j.2 hk⟩) := by
  intro i j hij
  exact hσ ⟨i.1, lt_of_lt_of_le i.2 hk⟩ ⟨j.1, lt_of_lt_of_le j.2 hk⟩ hij

/-- Along any forward-independent `m`-tuple, there are at most `(t + 1) * M` unmarked steps,
where `M = ⌊32 * (t + 1)^2 * q * log q⌋ + 1`. -/
private lemma card_unmarked_steps_le {t q m : ℕ} [Fact q.Prime]
    (σ : Fin m → DStarVert t q) (hσ : IsForwardIndep (@DStarArc t q) σ) :
    (Finset.univ.filter (fun i : Fin m =>
      ¬ DStarMarked i.1 (fun j : Fin i.1 => σ ⟨j.1, lt_trans j.2 i.2⟩) (σ i))).card ≤
      (t + 1) * (Nat.floor (32 * ((t + 1 : ℕ) : ℝ) ^ 2 * (q : ℝ) * Real.log (q : ℝ)) + 1) := by
  have hq : 2 ≤ q := (Fact.out : q.Prime).two_le
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  let M : ℕ := Nat.floor (32 * ((t + 1 : ℕ) : ℝ) ^ 2 * (q : ℝ) * Real.log (q : ℝ)) + 1
  let UIdx : Finset (Fin m) := Finset.univ.filter (fun i : Fin m =>
    ¬ DStarMarked i.1 (fun j : Fin i.1 => σ ⟨j.1, lt_trans j.2 i.2⟩) (σ i))
  let ψ : Fin m → ℕ := fun i =>
    bestEll (fun j : Fin i.1 => σ ⟨j.1, lt_trans j.2 i.2⟩)
      (rankW (fun j : Fin i.1 => σ ⟨j.1, lt_trans j.2 i.2⟩) (σ i).1.2)
  have hψ_le : ∀ i ∈ UIdx, ψ i ≤ t := by
    intro i _
    have hval : IsForwardIndep (@DStarArc t q)
        (Fin.snoc (fun j : Fin i.1 => σ ⟨j.1, lt_trans j.2 i.2⟩) (σ i)) := by
      rw [← pref_succ_eq_snoc σ i.1 i.2]
      exact isForwardIndep_pref hσ (i.1 + 1) i.2
    exact le_trans (bestEll_le _ _) (rankW_le_t_of_snoc hval)
  -- Show each `ℓ ∈ range (t + 1)` appears at most `M` times among unmarked indices.
  have hfiber_le : ∀ ℓ ∈ Finset.range (t + 1), (UIdx.filter (fun i => ψ i = ℓ)).card ≤ M := by
    intro ℓ _
    let Sℓ := UIdx.filter (fun i => ψ i = ℓ)
    let α : ℝ := 1 - 1 / (16 * ((t + 1 : ℕ) : ℝ) * (q : ℝ))
    have hden_ge : (2 : ℝ) ≤ 16 * ((t + 1 : ℕ) : ℝ) * (q : ℝ) := by
      have ht1 : (1 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos t
      nlinarith
    have hα_nonneg : 0 ≤ α := by
      dsimp only [α]
      have hdiv : 1 / (16 * ((t + 1 : ℕ) : ℝ) * (q : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      linarith
    have hα_le_one : α ≤ 1 := by
      dsimp only [α]
      have : 0 ≤ 1 / (16 * ((t + 1 : ℕ) : ℝ) * (q : ℝ)) := by positivity
      linarith
    -- Induction on prefix length `k ≤ m`: `|U_ℓ^(pref k)| ≤ 2 * q^t * α^(|{i ∈ Sℓ | i < k}|)`.
    have hind : ∀ (k : ℕ) (hk : k ≤ m),
        ((USet (fun j : Fin k => σ ⟨j.1, lt_of_lt_of_le j.2 hk⟩) ℓ).card : ℝ) ≤
          (2 * (q : ℝ) ^ t) * α ^ (Sℓ.filter (fun i : Fin m => i.1 < k)).card := by
      intro k
      induction k with
      | zero =>
        intro hk
        have hempty : (Sℓ.filter (fun i : Fin m => i.1 < 0)).card = 0 := by simp
        rw [hempty, pow_zero, mul_one]
        have hcard : (USet (fun j : Fin 0 => σ ⟨j.1, lt_of_lt_of_le j.2 hk⟩) ℓ).card ≤ 2 * q ^ t := by
          calc
            (USet (fun j : Fin 0 => σ ⟨j.1, lt_of_lt_of_le j.2 hk⟩) ℓ).card
                ≤ Fintype.card (PG t q) := Finset.card_le_univ _
            _ = pgCard t q := card_PG_eq t q
            _ ≤ 2 * q ^ t := (pgCard_bounds hq).2
        exact_mod_cast hcard
      | succ k ih =>
        intro hk
        let ik : Fin m := ⟨k, hk⟩
        have hk_le : k ≤ m := Nat.le_of_succ_le hk
        have hprev := ih hk_le
        have hsnoc_eq := pref_succ_eq_snoc σ k hk
        by_cases hik : ik ∈ Sℓ
        · have hcnt :
              (Sℓ.filter (fun i : Fin m => i.1 < k + 1)).card =
                (Sℓ.filter (fun i : Fin m => i.1 < k)).card + 1 := by
            have hset : Sℓ.filter (fun i : Fin m => i.1 < k + 1) =
                insert ik (Sℓ.filter (fun i : Fin m => i.1 < k)) := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_insert, ik]
              constructor
              · rintro ⟨hiS, hilt⟩
                by_cases heq : i.1 = k
                · exact Or.inl (Fin.ext heq)
                · exact Or.inr ⟨hiS, by omega⟩
              · rintro (rfl | ⟨hiS, hilt⟩)
                · exact ⟨hik, Nat.lt_succ_self k⟩
                · exact ⟨hiS, by omega⟩
            have hnot : ik ∉ Sℓ.filter (fun i : Fin m => i.1 < k) := by
              simp [ik]
            rw [hset, Finset.card_insert_of_notMem hnot]
          rw [hcnt, pow_succ, hsnoc_eq]
          have hval : IsForwardIndep (@DStarArc t q)
              (Fin.snoc (fun j : Fin k => σ ⟨j.1, by omega⟩) (σ ik)) := by
            rw [← hsnoc_eq]
            exact isForwardIndep_pref hσ (k + 1) hk
          have hunm : ¬ DStarMarked k (fun j : Fin k => σ ⟨j.1, by omega⟩) (σ ik) :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hik).1).2
          have hψ_eq : bestEll (fun j : Fin k => σ ⟨j.1, by omega⟩)
              (rankW (fun j : Fin k => σ ⟨j.1, by omega⟩) (σ ik).1.2) = ℓ :=
            (Finset.mem_filter.mp hik).2
          have hsh := (unmarked_step_shrink hval hunm).2
          rw [hψ_eq] at hsh
          calc
            ((USet (Fin.snoc (fun j : Fin k => σ ⟨j.1, by omega⟩) (σ ik)) ℓ).card : ℝ)
                ≤ α * ((USet (fun j : Fin k => σ ⟨j.1, by omega⟩) ℓ).card : ℝ) := hsh
            _ ≤ α * ((2 * (q : ℝ) ^ t) * α ^ (Sℓ.filter (fun i : Fin m => i.1 < k)).card) :=
                mul_le_mul_of_nonneg_left hprev hα_nonneg
            _ = (2 * (q : ℝ) ^ t) * (α ^ (Sℓ.filter (fun i : Fin m => i.1 < k)).card * α) := by ring
        · have hcnt :
              (Sℓ.filter (fun i : Fin m => i.1 < k + 1)).card =
                (Sℓ.filter (fun i : Fin m => i.1 < k)).card := by
            congr 1
            ext i
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hiS, hilt⟩
              refine ⟨hiS, ?_⟩
              by_contra hge
              have heq : i = ik := Fin.ext (by dsimp only [ik]; omega)
              exact hik (heq ▸ hiS)
            · rintro ⟨hiS, hilt⟩
              exact ⟨hiS, by omega⟩
          rw [hcnt, hsnoc_eq]
          have hmono : ((USet (Fin.snoc (fun j : Fin k => σ ⟨j.1, by omega⟩) (σ ik)) ℓ).card : ℝ) ≤
              ((USet (fun j : Fin k => σ ⟨j.1, by omega⟩) ℓ).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (USet_snoc_subset _ _ ℓ)
          exact le_trans hmono hprev
    -- Now derive a contradiction if `M < Sℓ.card`.
    by_contra hgt
    push Not at hgt
    have hgt' : M < Sℓ.card := hgt
    have hne : Sℓ.Nonempty := Finset.card_pos.mp (by omega)
    let imax : Fin m := Sℓ.max' hne
    have himax_mem : imax ∈ Sℓ := Finset.max'_mem Sℓ hne
    have hprev_eq : Sℓ.filter (fun i : Fin m => i.1 < imax.1) = Sℓ.erase imax := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hiS, hilt⟩
        exact ⟨fun heq => by rw [heq] at hilt; exact lt_irrefl _ hilt, hiS⟩
      · rintro ⟨hne', hiS⟩
        have hle : i ≤ imax := Finset.le_max' Sℓ i hiS
        exact ⟨hiS, Fin.lt_def.mp (lt_of_le_of_ne hle hne')⟩
    have hcnt_ge : M ≤ (Sℓ.filter (fun i : Fin m => i.1 < imax.1)).card := by
      rw [hprev_eq, Finset.card_erase_of_mem himax_mem]
      omega
    -- On one hand, `1 ≤ |U_ℓ^(pref imax)|`.
    have hval_max : IsForwardIndep (@DStarArc t q)
        (Fin.snoc (fun j : Fin imax.1 => σ ⟨j.1, lt_trans j.2 imax.2⟩) (σ imax)) := by
      rw [← pref_succ_eq_snoc σ imax.1 imax.2]
      exact isForwardIndep_pref hσ (imax.1 + 1) imax.2
    have hunm_max : ¬ DStarMarked imax.1
        (fun j : Fin imax.1 => σ ⟨j.1, lt_trans j.2 imax.2⟩) (σ imax) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp himax_mem).1).2
    have hψ_max : bestEll (fun j : Fin imax.1 => σ ⟨j.1, lt_trans j.2 imax.2⟩)
        (rankW (fun j : Fin imax.1 => σ ⟨j.1, lt_trans j.2 imax.2⟩) (σ imax).1.2) = ℓ :=
      (Finset.mem_filter.mp himax_mem).2
    have hpos_max : 1 ≤ (USet (fun j : Fin imax.1 => σ ⟨j.1, lt_trans j.2 imax.2⟩) ℓ).card := by
      have h1 := (unmarked_step_shrink hval_max hunm_max).1
      rwa [hψ_max] at h1
    have hpos_maxR : (1 : ℝ) ≤
        ((USet (fun j : Fin imax.1 => σ ⟨j.1, lt_trans j.2 imax.2⟩) ℓ).card : ℝ) := by
      exact_mod_cast hpos_max
    -- On the other hand, `2 * q^t * α^M < 1`.
    have hupper_max := hind imax.1 (le_of_lt imax.2)
    have hα_pow : α ^ (Sℓ.filter (fun i : Fin m => i.1 < imax.1)).card ≤ α ^ M :=
      pow_le_pow_of_le_one hα_nonneg hα_le_one hcnt_ge
    have hα_exp : α ^ M ≤ Real.exp (- (M : ℝ) / (16 * ((t + 1 : ℕ) : ℝ) * (q : ℝ))) := by
      have h1 : α ≤ Real.exp (- (1 / (16 * ((t + 1 : ℕ) : ℝ) * (q : ℝ)))) := by
        have := Real.add_one_le_exp (- (1 / (16 * ((t + 1 : ℕ) : ℝ) * (q : ℝ))))
        dsimp only [α]
        linarith
      calc
        α ^ M ≤ (Real.exp (- (1 / (16 * ((t + 1 : ℕ) : ℝ) * (q : ℝ))))) ^ M :=
          pow_le_pow_left₀ hα_nonneg h1 M
        _ = Real.exp ((M : ℝ) * (- (1 / (16 * ((t + 1 : ℕ) : ℝ) * (q : ℝ))))) :=
          (Real.exp_nat_mul _ M).symm
        _ = Real.exp (- (M : ℝ) / (16 * ((t + 1 : ℕ) : ℝ) * (q : ℝ))) := by
          congr 1; ring
    have hM_gt : 32 * ((t + 1 : ℕ) : ℝ) ^ 2 * (q : ℝ) * Real.log (q : ℝ) < (M : ℝ) := by
      have h := Nat.lt_floor_add_one (32 * ((t + 1 : ℕ) : ℝ) ^ 2 * (q : ℝ) * Real.log (q : ℝ))
      simpa [M, Nat.cast_add, Nat.cast_one] using h
    have hexp_le :
        Real.exp (- (M : ℝ) / (16 * ((t + 1 : ℕ) : ℝ) * (q : ℝ))) ≤
          Real.exp (- (((2 * (t + 1) : ℕ) : ℝ) * Real.log (q : ℝ))) := by
      apply Real.exp_le_exp.mpr
      have hden_pos : (0 : ℝ) < 16 * ((t + 1 : ℕ) : ℝ) * (q : ℝ) := by positivity
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ hden_pos]
      have hcast : (((2 * (t + 1) : ℕ) : ℝ) * Real.log (q : ℝ)) *
          (16 * ((t + 1 : ℕ) : ℝ) * (q : ℝ)) =
          32 * ((t + 1 : ℕ) : ℝ) ^ 2 * (q : ℝ) * Real.log (q : ℝ) := by
        push_cast
        ring
      linarith
    have hqt_lt : 2 * (q : ℝ) ^ t < (q : ℝ) ^ (2 * (t + 1)) := by
      have h1 : 2 * q ^ t < q ^ (2 * (t + 1)) := by
        calc
          2 * q ^ t ≤ q * q ^ t := Nat.mul_le_mul_right _ hq
          _ = q ^ (t + 1) := (pow_succ' q t).symm
          _ < q ^ (2 * (t + 1)) := Nat.pow_lt_pow_right (by omega) (by omega)
      exact_mod_cast h1
    have hprod_lt : (2 * (q : ℝ) ^ t) * α ^ M < 1 := by
      have hq_exp : (q : ℝ) ^ (2 * (t + 1)) =
          Real.exp (((2 * (t + 1) : ℕ) : ℝ) * Real.log (q : ℝ)) := by
        rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
      calc
        (2 * (q : ℝ) ^ t) * α ^ M
            ≤ (2 * (q : ℝ) ^ t) * Real.exp (- (((2 * (t + 1) : ℕ) : ℝ) * Real.log (q : ℝ))) :=
              mul_le_mul_of_nonneg_left (le_trans hα_exp hexp_le) (by positivity)
        _ < (q : ℝ) ^ (2 * (t + 1)) *
              Real.exp (- (((2 * (t + 1) : ℕ) : ℝ) * Real.log (q : ℝ))) :=
              mul_lt_mul_of_pos_right hqt_lt (Real.exp_pos _)
        _ = Real.exp (((2 * (t + 1) : ℕ) : ℝ) * Real.log (q : ℝ)) *
              Real.exp (- (((2 * (t + 1) : ℕ) : ℝ) * Real.log (q : ℝ))) := by rw [hq_exp]
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hfinal : (1 : ℝ) ≤ (2 * (q : ℝ) ^ t) * α ^ M := by
      calc
        (1 : ℝ) ≤ ((USet (fun j : Fin imax.1 => σ ⟨j.1, lt_trans j.2 imax.2⟩) ℓ).card : ℝ) := hpos_maxR
        _ ≤ (2 * (q : ℝ) ^ t) * α ^ (Sℓ.filter (fun i : Fin m => i.1 < imax.1)).card := hupper_max
        _ ≤ (2 * (q : ℝ) ^ t) * α ^ M := mul_le_mul_of_nonneg_left hα_pow (by positivity)
    linarith
  -- Sum over `ℓ ∈ range (t + 1)`.
  have hU_sub : UIdx ⊆ (Finset.range (t + 1)).biUnion (fun ℓ => UIdx.filter (fun i => ψ i = ℓ)) := by
    intro i hi
    exact Finset.mem_biUnion.mpr
      ⟨ψ i, Finset.mem_range.mpr (Nat.lt_succ_of_le (hψ_le i hi)),
       Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
  calc
    UIdx.card ≤ ((Finset.range (t + 1)).biUnion (fun ℓ => UIdx.filter (fun i => ψ i = ℓ))).card :=
      Finset.card_le_card hU_sub
    _ ≤ ∑ ℓ ∈ Finset.range (t + 1), (UIdx.filter (fun i => ψ i = ℓ)).card := Finset.card_biUnion_le
    _ ≤ ∑ _ℓ ∈ Finset.range (t + 1), M := Finset.sum_le_sum hfiber_le
    _ = (t + 1) * M := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Wrapper applying `tuple_tree_counting` to forward-independent `k`-tuples in `D*(t, q)`. -/
private lemma fwi_DStar_le_tree (t q k : ℕ) [Fact q.Prime] (ht : 1 ≤ t)
    (Δ h w : ℕ) (hΔ : Fintype.card (DStarVert t q) ≤ Δ)
    (hhΔ : h ≤ Δ) (hh : (t + 1) * 85 * q ^ t ≤ h)
    (hw : (t + 1) * (Nat.floor (32 * ((t + 1 : ℕ) : ℝ) ^ 2 * (q : ℝ) * Real.log (q : ℝ)) + 1) ≤ w)
    (hwk : w ≤ k) :
    fwi (@DStarArc t q) k ≤ 2 ^ k * Δ ^ w * h ^ (k - w) := by
  have htree :=
    tuple_tree_counting
      (V := DStarVert t q)
      (Valid := fun m σ => IsForwardIndep (@DStarArc t q) σ)
      (hprefix := fun m σ hσ i j hij => hσ i.castSucc j.castSucc hij)
      (Marked := @DStarMarked t q _)
      (Δ := Δ) (h := h) (w := w)
      hhΔ
      (hchildren := fun _ _ _ => le_trans (Finset.card_le_univ _) hΔ)
      (hmarked := fun _ σ _ => le_trans (card_marked_children_le ht σ) hh)
      (hunmarked := fun _ σ hσ => le_trans (card_unmarked_steps_le σ hσ) hw)
      k hwk
  unfold fwi
  exact htree

end FwiBound

/-! ### Lemma 2.11: Counting Forward-Independent `k`-Tuples in `D*(t, q)` -/

/-- Bradač Lemma 2.11 (`lem:fw-ind-sets-s1`): for every `t ≥ 2`, there exists `C = C(t) ≥ 2`
such that for every prime `q ≥ C` and every `k ≥ C * q * (log q)^2`,
`fwi (@DStarArc t q) k ≤ (C * q^t)^k`. -/
theorem fwi_DStar_bound (t : ℕ) (ht : 2 ≤ t) :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ (q : ℕ) [Fact q.Prime], C ≤ (q : ℝ) →
      ∀ (k : ℕ), C * (q : ℝ) * (Real.log (q : ℝ)) ^ 2 ≤ (k : ℝ) →
        (fwi (@DStarArc t q) k : ℝ) ≤ (C * (q : ℝ) ^ t) ^ k := by
  let s : ℝ := ((t + 1 : ℕ) : ℝ)
  have hs3 : (3 : ℝ) ≤ s := by
    dsimp only [s]
    exact_mod_cast (by omega : 3 ≤ t + 1)
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have hs2 : (9 : ℝ) ≤ s ^ 2 := by nlinarith
  have hs3_pow : (27 : ℝ) ≤ s ^ 3 := by
    have : s ^ 3 = s * s ^ 2 := by ring
    nlinarith
  have hs4 : (81 : ℝ) ≤ s ^ 4 := by
    have : s ^ 4 = (s ^ 2) ^ 2 := by ring
    nlinarith
  have hs_le_s4 : s ≤ s ^ 4 := by
    have : s ^ 4 = s * s ^ 3 := by ring
    nlinarith
  have hs3_le_s4 : s ^ 3 ≤ s ^ 4 := by
    have : s ^ 4 = s * s ^ 3 := by ring
    nlinarith
  refine ⟨340 * s ^ 4, by linarith, ?_⟩
  intro q _ hqC k hk
  have hq : 2 ≤ q := (Fact.out : q.Prime).two_le
  have hq4R : (4 : ℝ) ≤ (q : ℝ) := by linarith
  have hq4 : 4 ≤ q := by exact_mod_cast hq4R
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hlog_ge_one : (1 : ℝ) ≤ Real.log (q : ℝ) := by
    have hexp : Real.exp 1 ≤ (q : ℝ) := by linarith [Real.exp_one_lt_d9]
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (q : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp
  have hlog_pos : (0 : ℝ) < Real.log (q : ℝ) := by linarith
  -- Tree-counting parameters `Δ, h, w`.
  let Δ : ℕ := pgCard t q * pgDeg t q
  let h : ℕ := (t + 1) * 85 * q ^ t
  let M : ℕ := Nat.floor (32 * s ^ 2 * (q : ℝ) * Real.log (q : ℝ)) + 1
  let w : ℕ := (t + 1) * M
  -- Bounds on `Δ`: `q^(t + 1) ≤ Δ ≤ q^(2 * t)`.
  have hΔ_lo : q ^ (t + 1) ≤ Δ := by
    calc
      q ^ (t + 1) ≤ q ^ (t + (t - 1)) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = q ^ t * q ^ (t - 1) := pow_add q t (t - 1)
      _ ≤ pgCard t q * pgDeg t q :=
        Nat.mul_le_mul (pgCard_bounds hq).1 (pgDeg_bounds (by omega) hq).1
  have hΔ_hi : Δ ≤ q ^ (2 * t) := by
    calc
      pgCard t q * pgDeg t q ≤ (2 * q ^ t) * (2 * q ^ (t - 1)) :=
        Nat.mul_le_mul (pgCard_bounds hq).2 (pgDeg_bounds (by omega) hq).2
      _ = 4 * q ^ (t + (t - 1)) := by rw [pow_add]; ring
      _ ≤ q * q ^ (t + (t - 1)) := Nat.mul_le_mul_right _ hq4
      _ = q ^ (t + (t - 1) + 1) := (pow_succ' q _).symm
      _ = q ^ (2 * t) := by congr 1; omega
  -- Check `h ≤ Δ`.
  have hhΔ : h ≤ Δ := by
    have h85_le_q : (t + 1) * 85 ≤ q := by
      have hR : (((t + 1) * 85 : ℕ) : ℝ) ≤ (q : ℝ) := by
        have hcast : (((t + 1) * 85 : ℕ) : ℝ) = 85 * s := by
          dsimp only [s]; push_cast; ring
        linarith
      exact_mod_cast hR
    calc
      h = ((t + 1) * 85) * q ^ t := rfl
      _ ≤ q * q ^ t := Nat.mul_le_mul_right _ h85_le_q
      _ = q ^ (t + 1) := (pow_succ' q t).symm
      _ ≤ Δ := hΔ_lo
  -- Upper bound on `w : ℝ`.
  have hwR : (w : ℝ) ≤ 33 * s ^ 3 * (q : ℝ) * Real.log (q : ℝ) := by
    have hfloor : (Nat.floor (32 * s ^ 2 * (q : ℝ) * Real.log (q : ℝ)) : ℝ) ≤
        32 * s ^ 2 * (q : ℝ) * Real.log (q : ℝ) := Nat.floor_le (by positivity)
    have hone : (1 : ℝ) ≤ s ^ 2 * (q : ℝ) * Real.log (q : ℝ) := by
      calc
        (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ s ^ 2 * (q : ℝ) * Real.log (q : ℝ) :=
          mul_le_mul (mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith))
            hlog_ge_one (by norm_num) (by positivity)
    have hMR : (M : ℝ) ≤ 33 * s ^ 2 * (q : ℝ) * Real.log (q : ℝ) := by
      dsimp only [M]; push_cast; linarith
    have hw_cast : (w : ℝ) = s * (M : ℝ) := by
      dsimp only [w, s]; push_cast; ring
    rw [hw_cast]
    calc
      s * (M : ℝ) ≤ s * (33 * s ^ 2 * (q : ℝ) * Real.log (q : ℝ)) :=
        mul_le_mul_of_nonneg_left hMR hs0
      _ = 33 * s ^ 3 * (q : ℝ) * Real.log (q : ℝ) := by ring
  -- Check `w ≤ k`.
  have hwk : w ≤ k := by
    have hlog_sq : Real.log (q : ℝ) ≤ (Real.log (q : ℝ)) ^ 2 := by
      simpa [sq] using mul_le_mul_of_nonneg_right hlog_ge_one (le_of_lt hlog_pos)
    have hR : (w : ℝ) ≤ (k : ℝ) := by
      calc
        (w : ℝ) ≤ 33 * s ^ 3 * (q : ℝ) * Real.log (q : ℝ) := hwR
        _ ≤ (340 * s ^ 4) * (q : ℝ) * Real.log (q : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hq_pos)) (le_of_lt hlog_pos)
        _ ≤ (340 * s ^ 4) * (q : ℝ) * (Real.log (q : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left hlog_sq (by positivity)
        _ ≤ (k : ℝ) := hk
    exact_mod_cast hR
  -- Apply `tuple_tree_counting` via the helper wrapper.
  have hfwi_le : fwi (@DStarArc t q) k ≤ 2 ^ k * Δ ^ w * h ^ (k - w) :=
    fwi_DStar_le_tree t q k (by omega) Δ h w (le_of_eq (card_DStarVert_eq t q)) hhΔ le_rfl le_rfl hwk
  -- Simplify `h^(k - w) ≤ h^k`, `Δ^w ≤ q^(2 * t * w) ≤ 2^k`, and `4 * h ≤ C * q^t`.
  have hh_pos : 1 ≤ h :=
    Nat.mul_le_mul (by omega : 1 ≤ (t + 1) * 85) (Nat.one_le_pow t q (by omega))
  have hpow_h : h ^ (k - w) ≤ h ^ k := Nat.pow_le_pow_right hh_pos (Nat.sub_le k w)
  have hΔw_le : (Δ : ℝ) ^ w ≤ (2 : ℝ) ^ k := by
    have hΔR : (Δ : ℝ) ≤ (q : ℝ) ^ (2 * t) := by
      have h' : (Δ : ℝ) ≤ ((q ^ (2 * t) : ℕ) : ℝ) := Nat.cast_le.mpr hΔ_hi
      simpa only [Nat.cast_pow] using h'
    have h1 : (Δ : ℝ) ^ w ≤ (q : ℝ) ^ (2 * t * w) := by
      calc
        (Δ : ℝ) ^ w ≤ ((q : ℝ) ^ (2 * t)) ^ w := pow_le_pow_left₀ (Nat.cast_nonneg _) hΔR w
        _ = (q : ℝ) ^ (2 * t * w) := (pow_mul _ _ _).symm
    have h2 : (q : ℝ) ^ (2 * t * w) ≤ (2 : ℝ) ^ k := by
      have hq_exp : (q : ℝ) ^ (2 * t * w) =
          Real.exp (((2 * t * w : ℕ) : ℝ) * Real.log (q : ℝ)) := by
        rw [Real.exp_nat_mul, Real.exp_log hq_pos]
      have h2_exp : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      rw [hq_exp, h2_exp]
      apply Real.exp_le_exp.mpr
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have ht_le_s : (t : ℝ) ≤ s := by
        dsimp only [s]; exact_mod_cast Nat.le_succ t
      have hstep1 : (((2 * t * w : ℕ) : ℝ) * Real.log (q : ℝ)) ≤
          66 * s ^ 4 * (q : ℝ) * (Real.log (q : ℝ)) ^ 2 := by
        push_cast
        have htw : (t : ℝ) * (w : ℝ) ≤ s * (33 * s ^ 3 * (q : ℝ) * Real.log (q : ℝ)) :=
          mul_le_mul ht_le_s hwR (Nat.cast_nonneg _) hs0
        have h2tw : 2 * (t : ℝ) * (w : ℝ) ≤ 66 * s ^ 4 * (q : ℝ) * Real.log (q : ℝ) := by
          linarith [show s * (33 * s ^ 3 * (q : ℝ) * Real.log (q : ℝ)) =
            33 * s ^ 4 * (q : ℝ) * Real.log (q : ℝ) by ring]
        calc
          2 * (t : ℝ) * (w : ℝ) * Real.log (q : ℝ)
              ≤ (66 * s ^ 4 * (q : ℝ) * Real.log (q : ℝ)) * Real.log (q : ℝ) :=
                mul_le_mul_of_nonneg_right h2tw (le_of_lt hlog_pos)
          _ = 66 * s ^ 4 * (q : ℝ) * (Real.log (q : ℝ)) ^ 2 := by ring
      have hstep2 : 66 * s ^ 4 * (q : ℝ) * (Real.log (q : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) * (k : ℝ) := by
        have hql : 0 ≤ (q : ℝ) * (Real.log (q : ℝ)) ^ 2 := by positivity
        have hmul : 132 * s ^ 4 * ((q : ℝ) * (Real.log (q : ℝ)) ^ 2) ≤
            340 * s ^ 4 * ((q : ℝ) * (Real.log (q : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) hql
        linarith
      have hstep3 : (1 / 2 : ℝ) * (k : ℝ) ≤ (k : ℝ) * Real.log 2 := by
        simpa [mul_comm] using mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg k)
      exact le_trans hstep1 (le_trans hstep2 hstep3)
    exact le_trans h1 h2
  have h4h_le : 4 * (h : ℝ) ≤ (340 * s ^ 4) * (q : ℝ) ^ t := by
    have hh_cast : (h : ℝ) = 85 * s * (q : ℝ) ^ t := by
      dsimp only [h, s]; push_cast; ring
    rw [hh_cast]
    calc
      4 * (85 * s * (q : ℝ) ^ t) = (340 * s) * (q : ℝ) ^ t := by ring
      _ ≤ (340 * s ^ 4) * (q : ℝ) ^ t :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hfwiR : (fwi (@DStarArc t q) k : ℝ) ≤ (2 : ℝ) ^ k * (Δ : ℝ) ^ w * (h : ℝ) ^ k := by
    have hnat : fwi (@DStarArc t q) k ≤ 2 ^ k * Δ ^ w * h ^ k :=
      le_trans hfwi_le (Nat.mul_le_mul_left _ hpow_h)
    have hcast : (fwi (@DStarArc t q) k : ℝ) ≤ ((2 ^ k * Δ ^ w * h ^ k : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
  calc
    (fwi (@DStarArc t q) k : ℝ)
        ≤ (2 : ℝ) ^ k * (Δ : ℝ) ^ w * (h : ℝ) ^ k := hfwiR
    _ ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ k * (h : ℝ) ^ k := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hΔw_le (by positivity)
    _ = (4 * (h : ℝ)) ^ k := by
          rw [mul_pow, show (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k by
            rw [← mul_pow]; norm_num]
    _ ≤ ((340 * s ^ 4) * (q : ℝ) ^ t) ^ k :=
          pow_le_pow_left₀ (by positivity) h4h_le k

end JSP000819
