module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Tactic

/-!
# Projective Polarity Graph & Eigenvalue-Free Expander Mixing Lemma

Formalizes the finite projective space `PG(t, q)` over `ZMod q` (for prime `q`) via normalized
representative vectors in `(Fin (t + 1) → ZMod q)`, the standard polarity orthogonality relation
`dotProd x y = 0`, exact point/degree/common-neighbor counting via subspace dimension, and an
eigenvalue-free Expander Mixing Lemma proved directly by Cauchy–Schwarz.
-/

@[expose] public section

namespace JSP000819

/-! ### Vectors and Standard Dot Product -/

/-- Vectors in `(ZMod q)^(t + 1)`. -/
abbrev Vec (t q : ℕ) := Fin (t + 1) → ZMod q

/-- Standard bilinear dot product on `Vec t q`. -/
def dotProd {t q : ℕ} (x y : Vec t q) : ZMod q :=
  ∑ i : Fin (t + 1), x i * y i

lemma dotProd_comm {t q : ℕ} (x y : Vec t q) : dotProd x y = dotProd y x := by
  simp only [dotProd, mul_comm]

lemma dotProd_add_left {t q : ℕ} (x y z : Vec t q) :
    dotProd (x + y) z = dotProd x z + dotProd y z := by
  simp only [dotProd, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dotProd_add_right {t q : ℕ} (x y z : Vec t q) :
    dotProd x (y + z) = dotProd x y + dotProd x z := by
  simp only [dotProd, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma dotProd_smul_left {t q : ℕ} (c : ZMod q) (x y : Vec t q) :
    dotProd (c • x) y = c * dotProd x y := by
  simp only [dotProd, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma dotProd_smul_right {t q : ℕ} (c : ZMod q) (x y : Vec t q) :
    dotProd x (c • y) = c * dotProd x y := by
  rw [dotProd_comm, dotProd_smul_left, dotProd_comm]

lemma dotProd_zero_left {t q : ℕ} (x : Vec t q) : dotProd 0 x = 0 := by
  simp [dotProd]

lemma dotProd_zero_right {t q : ℕ} (x : Vec t q) : dotProd x 0 = 0 := by
  simp [dotProd]

/-! ### Normalized Projective Points `PG(t, q)` -/

/-- A vector is normalized if its first nonzero coordinate is `1`. -/
def IsNormalized {t q : ℕ} (v : Vec t q) : Prop :=
  ∃ i : Fin (t + 1), v i = 1 ∧ ∀ j : Fin (t + 1), j < i → v j = 0

instance instDecidablePredIsNormalized {t q : ℕ} : DecidablePred (@IsNormalized t q) := by
  intro v
  unfold IsNormalized
  infer_instance

/-- Points of projective space `PG(t, q)`, represented by normalized vectors in `Vec t q`. -/
abbrev PG (t q : ℕ) := { v : Vec t q // IsNormalized v }

lemma PG.ne_zero {t q : ℕ} [Fact q.Prime] (x : PG t q) : x.1 ≠ 0 := by
  rcases x.2 with ⟨i, hi, _⟩
  intro h0
  have h1 : (1 : ZMod q) = 0 := by
    calc
      (1 : ZMod q) = x.1 i := hi.symm
      _ = (0 : Vec t q) i := congrFun h0 i
      _ = 0 := rfl
  exact one_ne_zero h1

lemma PG.eq_of_smul_eq {t q : ℕ} [Fact q.Prime] {x y : PG t q} {c : ZMod q}
    (hc : c ≠ 0) (h : c • x.1 = y.1) : x = y := by
  rcases x with ⟨vx, ix, hix1, hix0⟩
  rcases y with ⟨vy, iy, hiy1, hiy0⟩
  dsimp only at h
  have hidx : ix = iy := by
    rcases lt_trichotomy ix iy with hlt | heq | hgt
    · have h0 : vy ix = 0 := hiy0 ix hlt
      have h1 : c = 0 := by
        calc
          c = c * 1 := (mul_one c).symm
          _ = c * vx ix := by rw [hix1]
          _ = (c • vx) ix := rfl
          _ = vy ix := congrFun h ix
          _ = 0 := h0
      exact False.elim (hc h1)
    · exact heq
    · have h0 : vx iy = 0 := hix0 iy hgt
      have h1 : (1 : ZMod q) = 0 := by
        calc
          (1 : ZMod q) = vy iy := hiy1.symm
          _ = (c • vx) iy := (congrFun h iy).symm
          _ = c * vx iy := rfl
          _ = c * 0 := by rw [h0]
          _ = 0 := mul_zero c
      exact False.elim (one_ne_zero h1)
  subst hidx
  have hc1 : c = 1 := by
    calc
      c = c * 1 := (mul_one c).symm
      _ = c * vx ix := by rw [hix1]
      _ = (c • vx) ix := rfl
      _ = vy ix := congrFun h ix
      _ = 1 := hiy1
  subst hc1
  apply Subtype.ext
  simpa using h

lemma exists_PG_smul {t q : ℕ} [Fact q.Prime] {v : Vec t q} (hv : v ≠ 0) :
    ∃ (x : PG t q) (c : ZMod q), c ≠ 0 ∧ c • x.1 = v := by
  let S : Finset (Fin (t + 1)) := Finset.univ.filter (fun i => v i ≠ 0)
  have hS : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply hv
    ext i
    by_contra hvi
    simp only [Pi.zero_apply] at hvi
    have hi : i ∈ S := by simp [S, hvi]
    rw [hne] at hi
    exact Finset.notMem_empty i hi
  let i := S.min' hS
  have hi_mem : i ∈ S := Finset.min'_mem S hS
  have hvi : v i ≠ 0 := (Finset.mem_filter.mp hi_mem).2
  have hlt_zero : ∀ j : Fin (t + 1), j < i → v j = 0 := by
    intro j hj
    by_contra hvj
    have hj_mem : j ∈ S := by simp [S, hvj]
    exact not_lt_of_ge (Finset.min'_le S j hj_mem) hj
  let u : Vec t q := (v i)⁻¹ • v
  have hu_norm : IsNormalized u := by
    refine ⟨i, ?_, ?_⟩
    · simp [u, inv_mul_cancel₀ hvi]
    · intro j hj
      simp [u, hlt_zero j hj]
  refine ⟨⟨u, hu_norm⟩, v i, hvi, ?_⟩
  ext j
  simp [u, mul_inv_cancel_left₀ hvi]

/-! ### Polarity Orthogonality Relation -/

/-- Orthogonality relation of the standard polarity on `PG(t, q)`. -/
def ortho {t q : ℕ} (x y : PG t q) : Prop :=
  dotProd x.1 y.1 = 0

instance instDecidableRelOrtho {t q : ℕ} : DecidableRel (@ortho t q) :=
  fun x y => inferInstanceAs (Decidable (dotProd x.1 y.1 = 0))

lemma ortho_symm {t q : ℕ} {x y : PG t q} (h : ortho x y) : ortho y x := by
  simpa [ortho, dotProd_comm] using h

/-! ### Counting Formulas and Arithmetic Bounds -/

/-- Number of points in `PG(t, q)`. -/
def pgCard (t q : ℕ) : ℕ := ∑ i ∈ Finset.range (t + 1), q ^ i

/-- Degree of each point in the polarity graph on `PG(t, q)`. -/
def pgDeg (t q : ℕ) : ℕ := ∑ i ∈ Finset.range t, q ^ i

/-- Number of common orthogonal neighbors of two distinct points in `PG(t, q)`. -/
def pgCommon (t q : ℕ) : ℕ := ∑ i ∈ Finset.range (t - 1), q ^ i

private lemma geomSum_mul_sub_one (q n : ℕ) (hq : 1 ≤ q) :
    (∑ i ∈ Finset.range n, q ^ i) * (q - 1) = q ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have h1 : 1 ≤ q ^ k := Nat.one_le_pow k q hq
    have h2 : q ^ k * (q - 1) = q ^ (k + 1) - q ^ k := by
      rw [Nat.mul_sub_left_distrib, mul_one, pow_succ]
    rw [h2]
    have h3 : q ^ k ≤ q ^ (k + 1) := by
      rw [pow_succ]
      exact Nat.le_mul_of_pos_right (q ^ k) hq
    omega

open Classical in
lemma card_PG_mem_submodule {t q : ℕ} [Fact q.Prime] (W : Submodule (ZMod q) (Vec t q)) :
    (Finset.univ.filter (fun y : PG t q => y.1 ∈ W)).card * (q - 1) =
      q ^ (Module.finrank (ZMod q) W) - 1 := by
  let S : Finset (PG t q) := Finset.univ.filter (fun y : PG t q => y.1 ∈ W)
  let U : Finset (ZMod q) := Finset.univ.erase 0
  let V : Finset (Vec t q) := Finset.univ.filter (fun v : Vec t q => v ∈ W ∧ v ≠ 0)
  have hU : U.card = q - 1 := by
    simp [U, Finset.card_erase_of_mem, ZMod.card]
  have hV : V.card = q ^ (Module.finrank (ZMod q) W) - 1 := by
    let W0 : Finset W := Finset.univ.erase 0
    have hW0 : W0.card = q ^ (Module.finrank (ZMod q) W) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
        Module.card_eq_pow_finrank (K := ZMod q) (V := W), ZMod.card]
    rw [← hW0]
    symm
    refine Finset.card_bij (fun (w : W) _ => w.1) ?_ ?_ ?_
    · intro w hw
      simp only [W0, Finset.mem_erase, Finset.mem_univ, and_true] at hw
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨w.2, fun h0 => hw (Subtype.ext h0)⟩
    · intro w₁ _ w₂ _ h
      exact Subtype.ext h
    · intro v hv
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine ⟨⟨v, hv.1⟩, ?_, rfl⟩
      simp only [W0, Finset.mem_erase, Finset.mem_univ, and_true]
      intro h0
      exact hv.2 (congrArg Subtype.val h0)
  have hbij : (S ×ˢ U).card = V.card := by
    refine Finset.card_bij (fun (p : PG t q × ZMod q) _ => p.2 • p.1.1) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, S, U, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true] at hp
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨W.smul_mem p.2 hp.1, smul_ne_zero hp.2 p.1.ne_zero⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_product, S, U, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true] at hp₁ hp₂
      have hmul : (p₂.2⁻¹ * p₁.2) • p₁.1.1 = p₂.1.1 := by
        rw [mul_smul, heq, inv_smul_smul₀ hp₂.2]
      have hne : p₂.2⁻¹ * p₁.2 ≠ 0 := mul_ne_zero (inv_ne_zero hp₂.2) hp₁.2
      have hx : p₁.1 = p₂.1 := PG.eq_of_smul_eq hne hmul
      have hc : p₁.2 = p₂.2 := by
        rw [hx] at heq
        have hsub : (p₁.2 - p₂.2) • p₂.1.1 = 0 := by
          rw [sub_smul, heq, sub_self]
        rcases smul_eq_zero.mp hsub with hc0 | hv0
        · exact sub_eq_zero.mp hc0
        · exact False.elim (p₂.1.ne_zero hv0)
      exact Prod.ext hx hc
    · intro v hv
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rcases exists_PG_smul hv.2 with ⟨x, c, hc, hcx⟩
      refine ⟨(x, c), ?_, hcx⟩
      simp only [Finset.mem_product, S, U, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true]
      refine ⟨?_, hc⟩
      have hx : x.1 = c⁻¹ • v := by
        rw [← hcx, inv_smul_smul₀ hc]
      rw [hx]
      exact W.smul_mem c⁻¹ hv.1
  rw [Finset.card_product, hU] at hbij
  rw [hbij, hV]

/-- Evaluation linear map `v ↦ (w ↦ dotProd v w)` from `Vec t q` to the dual of `W`. -/
private def evalOrtho {t q : ℕ} [Fact q.Prime] (W : Submodule (ZMod q) (Vec t q)) :
    Vec t q →ₗ[ZMod q] Module.Dual (ZMod q) W where
  toFun v :=
    { toFun := fun w => dotProd v w.1
      map_add' := fun w₁ w₂ => dotProd_add_right v w₁.1 w₂.1
      map_smul' := fun c w => by simp [dotProd_smul_right] }
  map_add' v₁ v₂ := by
    ext w
    exact dotProd_add_left v₁ v₂ w.1
  map_smul' c v := by
    ext w
    simp [dotProd_smul_left]

private lemma evalOrtho_surjective {t q : ℕ} [Fact q.Prime] (W : Submodule (ZMod q) (Vec t q)) :
    Function.Surjective (evalOrtho W) := by
  intro ψ
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective W.subtype W.ker_subtype
  let φ : Module.Dual (ZMod q) (Vec t q) := ψ.comp p
  let v : Vec t q := fun i => φ (Pi.single i 1)
  refine ⟨v, ?_⟩
  ext w
  have hw_decomp : w.1 = ∑ i : Fin (t + 1), w.1 i • Pi.single i (1 : ZMod q) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hφw : φ w.1 = ψ w := by
    change ψ (p (W.subtype w)) = ψ w
    have hpw : p (W.subtype w) = w := LinearMap.congr_fun hp w
    rw [hpw]
  calc
    evalOrtho W v w = dotProd v w.1 := rfl
    _ = ∑ i : Fin (t + 1), φ (Pi.single i 1) * w.1 i := rfl
    _ = ∑ i : Fin (t + 1), w.1 i * φ (Pi.single i 1) := by
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    _ = φ (∑ i : Fin (t + 1), w.1 i • Pi.single i (1 : ZMod q)) := by
      simp [map_sum, map_smul, smul_eq_mul]
    _ = φ w.1 := by rw [← hw_decomp]
    _ = ψ w := hφw

open Classical in
lemma card_PG_ortho_submodule {t q : ℕ} [Fact q.Prime] (W : Submodule (ZMod q) (Vec t q)) :
    (Finset.univ.filter (fun y : PG t q => ∀ w ∈ W, dotProd y.1 w = 0)).card * (q - 1) =
      q ^ (t + 1 - Module.finrank (ZMod q) W) - 1 := by
  let f := evalOrtho W
  have hker : ∀ y : PG t q, (∀ w ∈ W, dotProd y.1 w = 0) ↔ y.1 ∈ LinearMap.ker f := by
    intro y
    constructor
    · intro h
      rw [LinearMap.mem_ker]
      ext w
      exact h w.1 w.2
    · intro h w hw
      rw [LinearMap.mem_ker] at h
      exact LinearMap.congr_fun h ⟨w, hw⟩
  have hfilt :
      Finset.univ.filter (fun y : PG t q => ∀ w ∈ W, dotProd y.1 w = 0) =
        Finset.univ.filter (fun y : PG t q => y.1 ∈ LinearMap.ker f) := by
    ext y
    simp [hker y]
  rw [hfilt, card_PG_mem_submodule (LinearMap.ker f)]
  have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr (evalOrtho_surjective W)
  have hrank := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top, Subspace.dual_finrank_eq, Module.finrank_fin_fun] at hrank
  have hker_rank : Module.finrank (ZMod q) (LinearMap.ker f) = t + 1 - Module.finrank (ZMod q) W := by
    omega
  rw [hker_rank]

lemma card_PG_eq (t q : ℕ) [Fact q.Prime] : Fintype.card (PG t q) = pgCard t q := by
  classical
  have hq : 2 ≤ q := (Fact.out : q.Prime).two_le
  have hsub := card_PG_mem_submodule (⊤ : Submodule (ZMod q) (Vec t q))
  have hfilt : (Finset.univ.filter (fun y : PG t q => y.1 ∈ (⊤ : Submodule (ZMod q) (Vec t q)))).card =
      Fintype.card (PG t q) := by
    simp
  rw [hfilt, finrank_top, Module.finrank_fin_fun] at hsub
  have hgeom : pgCard t q * (q - 1) = q ^ (t + 1) - 1 :=
    geomSum_mul_sub_one q (t + 1) (by omega)
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q - 1) (hsub.trans hgeom.symm)

lemma card_ortho_eq (t q : ℕ) [Fact q.Prime] (x : PG t q) :
    (Finset.univ.filter (fun y : PG t q => ortho x y)).card = pgDeg t q := by
  have hq : 2 ≤ q := (Fact.out : q.Prime).two_le
  let W : Submodule (ZMod q) (Vec t q) := Submodule.span (ZMod q) {x.1}
  have hsub := card_PG_ortho_submodule W
  have hdim : Module.finrank (ZMod q) W = 1 := finrank_span_singleton x.ne_zero
  have hfilt :
      (Finset.univ.filter (fun y : PG t q => ortho x y)).card =
        (open Classical in (Finset.univ.filter (fun y : PG t q => ∀ w ∈ W, dotProd y.1 w = 0))).card := by
    refine congrArg Finset.card ?_
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hxy w hw
      rw [Submodule.mem_span_singleton] at hw
      rcases hw with ⟨c, rfl⟩
      rw [dotProd_smul_right, dotProd_comm, hxy, mul_zero]
    · intro h
      have hxW : x.1 ∈ W := Submodule.subset_span (Set.mem_singleton x.1)
      rw [ortho, dotProd_comm]
      exact h x.1 hxW
  rw [hdim] at hsub
  have hsub' : (Finset.univ.filter (fun y : PG t q => ortho x y)).card * (q - 1) = q ^ t - 1 := by
    rw [hfilt]
    simpa [Nat.add_sub_cancel] using hsub
  have hgeom : pgDeg t q * (q - 1) = q ^ t - 1 :=
    geomSum_mul_sub_one q t (by omega)
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q - 1) (hsub'.trans hgeom.symm)

lemma card_common_ortho_eq {t q : ℕ} [Fact q.Prime] (ht : 1 ≤ t) {x y : PG t q} (hxy : x ≠ y) :
    (Finset.univ.filter (fun z : PG t q => ortho x z ∧ ortho y z)).card = pgCommon t q := by
  have hq : 2 ≤ q := (Fact.out : q.Prime).two_le
  let W₁ : Submodule (ZMod q) (Vec t q) := Submodule.span (ZMod q) {x.1}
  let W₂ : Submodule (ZMod q) (Vec t q) := Submodule.span (ZMod q) {y.1}
  let W : Submodule (ZMod q) (Vec t q) := W₁ ⊔ W₂
  have hinf : W₁ ⊓ W₂ = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rcases Submodule.mem_span_singleton.mp hv.1 with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hv.2 with ⟨b, hb⟩
    by_contra hne
    have ha : a ≠ 0 := by
      intro ha0
      apply hne
      simp [ha0]
    have hb0 : b ≠ 0 := by
      intro hb0
      apply hne
      rw [← hb]
      simp [hb0]
    have hsmul : (b⁻¹ * a) • x.1 = y.1 := by
      rw [mul_smul, ← hb, inv_smul_smul₀ hb0]
    exact hxy (PG.eq_of_smul_eq (mul_ne_zero (inv_ne_zero hb0) ha) hsmul)
  have hdim : Module.finrank (ZMod q) W = 2 := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
    rw [hinf, finrank_bot, add_zero, finrank_span_singleton x.ne_zero,
      finrank_span_singleton y.ne_zero] at hsup
    exact hsup
  have hsub := card_PG_ortho_submodule W
  have hfilt :
      (Finset.univ.filter (fun z : PG t q => ortho x z ∧ ortho y z)).card =
        (open Classical in (Finset.univ.filter (fun z : PG t q => ∀ w ∈ W, dotProd z.1 w = 0))).card := by
    refine congrArg Finset.card ?_
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ⟨hxz, hyz⟩ w hw
      rcases Submodule.mem_sup.mp hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      rcases Submodule.mem_span_singleton.mp hw₁ with ⟨a, rfl⟩
      rcases Submodule.mem_span_singleton.mp hw₂ with ⟨b, rfl⟩
      rw [dotProd_add_right, dotProd_smul_right, dotProd_smul_right,
        dotProd_comm z.1 x.1, dotProd_comm z.1 y.1, hxz, hyz]
      simp
    · intro h
      have hxW : x.1 ∈ W :=
        Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton x.1))
      have hyW : y.1 ∈ W :=
        Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton y.1))
      exact ⟨by rw [ortho, dotProd_comm]; exact h x.1 hxW,
             by rw [ortho, dotProd_comm]; exact h y.1 hyW⟩
  rw [hdim] at hsub
  have hexp : t + 1 - 2 = t - 1 := by omega
  rw [hexp] at hsub
  have hsub' :
      (Finset.univ.filter (fun z : PG t q => ortho x z ∧ ortho y z)).card * (q - 1) =
        q ^ (t - 1) - 1 := by
    rw [hfilt]
    exact hsub
  have hgeom : pgCommon t q * (q - 1) = q ^ (t - 1) - 1 :=
    geomSum_mul_sub_one q (t - 1) (by omega)
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q - 1) (hsub'.trans hgeom.symm)

lemma pgCard_bounds {t q : ℕ} (hq : 2 ≤ q) :
    q ^ t ≤ pgCard t q ∧ pgCard t q ≤ 2 * q ^ t := by
  constructor
  · rw [pgCard, Finset.sum_range_succ]
    exact Nat.le_add_left _ _
  · have hgeom : pgCard t q * (q - 1) = q ^ (t + 1) - 1 :=
      geomSum_mul_sub_one q (t + 1) (by omega)
    have hle : pgCard t q * (q - 1) ≤ (2 * q ^ t) * (q - 1) := by
      rw [hgeom]
      have h1 : q ^ (t + 1) - 1 ≤ q ^ (t + 1) := Nat.sub_le _ _
      have h2 : q ^ (t + 1) = q ^ t * q := pow_succ q t
      have h3 : q ≤ 2 * (q - 1) := by omega
      calc
        q ^ (t + 1) - 1 ≤ q ^ (t + 1) := h1
        _ = q ^ t * q := h2
        _ ≤ q ^ t * (2 * (q - 1)) := Nat.mul_le_mul_left _ h3
        _ = (2 * q ^ t) * (q - 1) := by ring
    exact Nat.le_of_mul_le_mul_right hle (by omega)

lemma pgDeg_bounds {t q : ℕ} (ht : 1 ≤ t) (hq : 2 ≤ q) :
    q ^ (t - 1) ≤ pgDeg t q ∧ pgDeg t q ≤ 2 * q ^ (t - 1) := by
  have h : pgDeg t q = pgCard (t - 1) q := by
    simp only [pgDeg, pgCard, Nat.sub_add_cancel ht]
  rw [h]
  exact pgCard_bounds hq

lemma pgDeg_sub_pgCommon {t q : ℕ} (ht : 1 ≤ t) :
    pgDeg t q - pgCommon t q = q ^ (t - 1) := by
  have h : pgDeg t q = pgCommon t q + q ^ (t - 1) := by
    unfold pgDeg pgCommon
    conv_lhs => rw [← Nat.sub_add_cancel ht]
    rw [Finset.sum_range_succ]
  rw [h, Nat.add_sub_cancel_left]

lemma pgCommon_le_pgDeg {t q : ℕ} (ht : 1 ≤ t) :
    pgCommon t q ≤ pgDeg t q := by
  unfold pgCommon pgDeg
  refine Finset.sum_le_sum_of_subset ?_
  exact Finset.range_mono (by omega)

/-! ### Eigenvalue-Free Expander Mixing Lemma -/

/-- Number of ordered orthogonal pairs `(a, b)` with `a ∈ A` and `b ∈ B`. -/
def orthoEdges {t q : ℕ} (A B : Finset (PG t q)) : ℕ :=
  ∑ a ∈ A, (B.filter (fun b => ortho a b)).card

/-- Eigenvalue-free Expander Mixing Lemma for the polarity graph on `PG(t, q)`. -/
theorem expander_mixing_polarity {t q : ℕ} [Fact q.Prime] (ht : 1 ≤ t)
    (A B : Finset (PG t q)) :
    |(orthoEdges A B : ℝ) -
      ((pgDeg t q : ℝ) / (pgCard t q : ℝ)) * (A.card : ℝ) * (B.card : ℝ)| ≤
      Real.sqrt ((q : ℝ) ^ (t - 1)) * Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) := by
  have hq : 2 ≤ q := (Fact.out : q.Prime).two_le
  let n : ℝ := (pgCard t q : ℝ)
  let d : ℝ := (pgDeg t q : ℝ)
  let a : ℝ := (pgCommon t q : ℝ)
  have hn_pos : 0 < n := by
    have h1 : 1 ≤ pgCard t q := le_trans (Nat.one_le_pow t q (by omega)) (pgCard_bounds hq).1
    exact Nat.cast_pos.mpr (by omega : 0 < pgCard t q)
  have hn_ne : n ≠ 0 := ne_of_gt hn_pos
  have hsum_one : (∑ _x : PG t q, (1 : ℝ)) = n := by
    simp [n, card_PG_eq]
  let adj : PG t q → PG t q → ℝ := fun x y => if ortho x y then 1 else 0
  let indA : PG t q → ℝ := fun x => if x ∈ A then 1 else 0
  let indB : PG t q → ℝ := fun x => if x ∈ B then 1 else 0
  let u : PG t q → ℝ := fun x => indA x - (A.card : ℝ) / n
  let v : PG t q → ℝ := fun x => indB x - (B.card : ℝ) / n
  have hsum_indA : (∑ x : PG t q, indA x) = (A.card : ℝ) := by
    simp [indA]
  have hsum_indB : (∑ x : PG t q, indB x) = (B.card : ℝ) := by
    simp [indB]
  have hsum_u : (∑ x : PG t q, u x) = 0 := by
    simp only [u, Finset.sum_sub_distrib, hsum_indA, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, card_PG_eq]
    have hmul : (pgCard t q : ℝ) * ((A.card : ℝ) / n) = (A.card : ℝ) := by
      dsimp only [n]
      exact mul_div_cancel₀ _ hn_ne
    rw [hmul, sub_self]
  have hsum_u_sq : (∑ x : PG t q, (u x) ^ 2) ≤ (A.card : ℝ) := by
    have hexp : ∑ x : PG t q, (u x) ^ 2 =
        (A.card : ℝ) - (A.card : ℝ) ^ 2 / n := by
      have hterm : ∀ x : PG t q,
          (u x) ^ 2 = indA x - 2 * ((A.card : ℝ) / n) * indA x + ((A.card : ℝ) / n) ^ 2 := by
        intro x
        dsimp only [u, indA]
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hsum_indA, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_PG_eq]
      change (A.card : ℝ) - 2 * ((A.card : ℝ) / n) * (A.card : ℝ) +
        n * ((A.card : ℝ) / n) ^ 2 = (A.card : ℝ) - (A.card : ℝ) ^ 2 / n
      field_simp [hn_ne]
      ring
    rw [hexp]
    have hnonneg : 0 ≤ (A.card : ℝ) ^ 2 / n := by positivity
    linarith
  have hsum_v_sq : (∑ x : PG t q, (v x) ^ 2) ≤ (B.card : ℝ) := by
    have hexp : ∑ x : PG t q, (v x) ^ 2 =
        (B.card : ℝ) - (B.card : ℝ) ^ 2 / n := by
      have hterm : ∀ x : PG t q,
          (v x) ^ 2 = indB x - 2 * ((B.card : ℝ) / n) * indB x + ((B.card : ℝ) / n) ^ 2 := by
        intro x
        dsimp only [v, indB]
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hsum_indB, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_PG_eq]
      change (B.card : ℝ) - 2 * ((B.card : ℝ) / n) * (B.card : ℝ) +
        n * ((B.card : ℝ) / n) ^ 2 = (B.card : ℝ) - (B.card : ℝ) ^ 2 / n
      field_simp [hn_ne]
      ring
    rw [hexp]
    have hnonneg : 0 ≤ (B.card : ℝ) ^ 2 / n := by positivity
    linarith
  have hadj_symm : ∀ x y : PG t q, adj x y = adj y x := by
    intro x y
    dsimp only [adj]
    by_cases h : ortho x y
    · simp [h, ortho_symm h]
    · have h' : ¬ ortho y x := fun hyx => h (ortho_symm hyx)
      simp [h, h']
  have hadj_row : ∀ x : PG t q, (∑ y : PG t q, adj x y) = d := by
    intro x
    simp [adj, d, card_ortho_eq]
  have hadj_col : ∀ y : PG t q, (∑ x : PG t q, adj x y) = d := by
    intro y
    simp_rw [hadj_symm _ y]
    exact hadj_row y
  have hadj_common : ∀ y z : PG t q,
      (∑ x : PG t q, adj x y * adj x z) = if y = z then d else a := by
    intro y z
    by_cases hyz : y = z
    · subst hyz
      have hsq : ∀ x : PG t q, adj x y * adj x y = adj x y := by
        intro x
        dsimp only [adj]
        split_ifs <;> simp
      simp_rw [hsq]
      simp [hadj_col y]
    · have hprod : ∀ x : PG t q,
          adj x y * adj x z = if ortho y x ∧ ortho z x then 1 else 0 := by
        intro x
        dsimp only [adj]
        by_cases h1 : ortho x y <;> by_cases h2 : ortho x z
        · simp [h1, h2, ortho_symm h1, ortho_symm h2]
        · have h2' : ¬ ortho z x := fun hzx => h2 (ortho_symm hzx)
          simp [h1, h2, h2']
        · have h1' : ¬ ortho y x := fun hyx => h1 (ortho_symm hyx)
          simp [h1, h1', h2]
        · have h1' : ¬ ortho y x := fun hyx => h1 (ortho_symm hyx)
          simp [h1, h1', h2]
      simp_rw [hprod]
      simp [hyz, a, card_common_ortho_eq ht hyz]
  have hedges : (orthoEdges A B : ℝ) = ∑ x : PG t q, ∑ y : PG t q, adj x y * indA y * indB x := by
    have h1 : (orthoEdges A B : ℝ) = ∑ y ∈ A, ∑ x ∈ B, adj y x := by
      simp only [orthoEdges, Nat.cast_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [adj]
    rw [h1]
    have h2 : (∑ y ∈ A, ∑ x ∈ B, adj y x) =
        ∑ y : PG t q, ∑ x : PG t q, adj x y * indA y * indB x := by
      have hinner : ∀ y : PG t q,
          (if y ∈ A then ∑ x ∈ B, adj y x else 0) =
            ∑ x : PG t q, adj x y * indA y * indB x := by
        intro y
        by_cases hy : y ∈ A
        · simp only [hy, ↓reduceIte, indA, mul_one]
          rw [← Finset.univ_inter B, ← Finset.sum_ite_mem]
          refine Finset.sum_congr rfl fun x _ => ?_
          dsimp only [indB]
          split_ifs <;> simp [hadj_symm x y]
        · simp [hy, indA]
      rw [← Finset.univ_inter A, ← Finset.sum_ite_mem]
      refine Finset.sum_congr rfl fun y _ => hinner y
    rw [h2, Finset.sum_comm]
  let w : PG t q → ℝ := fun x => ∑ y : PG t q, adj x y * u y
  have hdiscrep :
      (orthoEdges A B : ℝ) - (d / n) * (A.card : ℝ) * (B.card : ℝ) =
        ∑ x : PG t q, w x * v x := by
    have hsum_w : (∑ x : PG t q, w x) = 0 := by
      calc
        ∑ x : PG t q, w x = ∑ x : PG t q, ∑ y : PG t q, adj x y * u y := rfl
        _ = ∑ y : PG t q, ∑ x : PG t q, adj x y * u y := Finset.sum_comm
        _ = ∑ y : PG t q, (∑ x : PG t q, adj x y) * u y := by
          refine Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ y : PG t q, d * u y := by simp_rw [hadj_col]
        _ = d * ∑ y : PG t q, u y := (Finset.mul_sum _ _ _).symm
        _ = 0 := by rw [hsum_u, mul_zero]
    have hstep1 : (∑ x : PG t q, w x * v x) = ∑ x : PG t q, w x * indB x := by
      calc
        ∑ x : PG t q, w x * v x
            = ∑ x : PG t q, (w x * indB x - w x * ((B.card : ℝ) / n)) := by
              refine Finset.sum_congr rfl fun x _ => by dsimp only [v]; ring
        _ = (∑ x : PG t q, w x * indB x) - (∑ x : PG t q, w x) * ((B.card : ℝ) / n) := by
              rw [Finset.sum_sub_distrib, Finset.sum_mul]
        _ = ∑ x : PG t q, w x * indB x := by rw [hsum_w, zero_mul, sub_zero]
    rw [hstep1]
    have hstep2 :
        (∑ x : PG t q, w x * indB x) =
          (∑ x : PG t q, ∑ y : PG t q, adj x y * indA y * indB x) -
            (d / n) * (A.card : ℝ) * (B.card : ℝ) := by
      have hexpand : ∀ x : PG t q,
          w x * indB x =
            (∑ y : PG t q, adj x y * indA y * indB x) -
              d * ((A.card : ℝ) / n) * indB x := by
        intro x
        calc
          w x * indB x
              = (∑ y : PG t q, adj x y * (indA y - (A.card : ℝ) / n)) * indB x := rfl
          _ = ((∑ y : PG t q, adj x y * indA y) -
                (∑ y : PG t q, adj x y) * ((A.card : ℝ) / n)) * indB x := by
                congr 1
                simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
          _ = (∑ y : PG t q, adj x y * indA y) * indB x -
                d * ((A.card : ℝ) / n) * indB x := by
                rw [hadj_row x, sub_mul]
          _ = (∑ y : PG t q, adj x y * indA y * indB x) -
                d * ((A.card : ℝ) / n) * indB x := by
                rw [Finset.sum_mul]
      simp_rw [hexpand, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_indB]
      ring
    rw [hstep2, ← hedges]
  have hsum_w_sq :
      (∑ x : PG t q, (w x) ^ 2) = (q : ℝ) ^ (t - 1) * ∑ y : PG t q, (u y) ^ 2 := by
    have hda : d - a = (q : ℝ) ^ (t - 1) := by
      dsimp only [d, a]
      rw [← Nat.cast_sub (pgCommon_le_pgDeg ht), pgDeg_sub_pgCommon ht, Nat.cast_pow]
    have h1 :
        (∑ x : PG t q, (w x) ^ 2) =
          ∑ x : PG t q, ∑ y : PG t q, ∑ z : PG t q, adj x y * adj x z * (u y * u z) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => by ring
    have h2 :
        (∑ x : PG t q, ∑ y : PG t q, ∑ z : PG t q, adj x y * adj x z * (u y * u z)) =
          ∑ y : PG t q, ∑ z : PG t q, (∑ x : PG t q, adj x y * adj x z) * (u y * u z) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_mul]
    rw [h1, h2]
    simp_rw [hadj_common]
    have hsplit : ∀ y z : PG t q,
        (if y = z then d else a) * (u y * u z) =
          (if y = z then (d - a) * (u y) ^ 2 else 0) + a * (u y * u z) := by
      intro y z
      by_cases hyz : y = z
      · subst hyz; simp; ring
      · simp [hyz]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hdiag :
        (∑ y : PG t q, ∑ z : PG t q, if y = z then (d - a) * (u y) ^ 2 else 0) =
          (d - a) * ∑ y : PG t q, (u y) ^ 2 := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum]
    have hoff : (∑ y : PG t q, ∑ z : PG t q, a * (u y * u z)) = 0 := by
      have hfactor :
          (∑ y : PG t q, ∑ z : PG t q, a * (u y * u z)) =
            a * (∑ y : PG t q, u y) * (∑ z : PG t q, u z) := by
        calc
          ∑ y : PG t q, ∑ z : PG t q, a * (u y * u z)
              = ∑ y : PG t q, (a * u y) * ∑ z : PG t q, u z := by
                refine Finset.sum_congr rfl fun y _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun z _ => by ring
          _ = (∑ y : PG t q, a * u y) * ∑ z : PG t q, u z := (Finset.sum_mul _ _ _).symm
          _ = a * (∑ y : PG t q, u y) * ∑ z : PG t q, u z := by rw [← Finset.mul_sum]
      rw [hfactor, hsum_u]
      simp
    rw [hdiag, hoff, add_zero, hda]
  have hsq_bound :
      ((orthoEdges A B : ℝ) - (d / n) * (A.card : ℝ) * (B.card : ℝ)) ^ 2 ≤
        (q : ℝ) ^ (t - 1) * ((A.card : ℝ) * (B.card : ℝ)) := by
    rw [hdiscrep]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (PG t q)) w v
    have hw_nonneg : 0 ≤ ∑ x : PG t q, (w x) ^ 2 :=
      Finset.sum_nonneg fun x _ => sq_nonneg (w x)
    have hv_nonneg : 0 ≤ ∑ x : PG t q, (v x) ^ 2 :=
      Finset.sum_nonneg fun x _ => sq_nonneg (v x)
    have hw_bound : (∑ x : PG t q, (w x) ^ 2) ≤ (q : ℝ) ^ (t - 1) * (A.card : ℝ) := by
      rw [hsum_w_sq]
      exact mul_le_mul_of_nonneg_left hsum_u_sq (by positivity)
    calc
      (∑ x : PG t q, w x * v x) ^ 2
          ≤ (∑ x : PG t q, (w x) ^ 2) * (∑ x : PG t q, (v x) ^ 2) := hcs
      _ ≤ ((q : ℝ) ^ (t - 1) * (A.card : ℝ)) * (B.card : ℝ) :=
          mul_le_mul hw_bound hsum_v_sq hv_nonneg (by positivity)
      _ = (q : ℝ) ^ (t - 1) * ((A.card : ℝ) * (B.card : ℝ)) := by ring
  have hsqrt := Real.sqrt_le_sqrt hsq_bound
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity)] at hsqrt
  exact hsqrt

end JSP000819
