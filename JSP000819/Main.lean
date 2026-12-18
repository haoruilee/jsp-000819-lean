module

public import JSP000819.Digraph
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# JSP-000819 / Erdős Problem #986: Main Theorem (Bradač 2026)

Combines the projective polarity digraph `D*(t, q)` (`Digraph.lean`) with Bertrand's postulate
(`Nat.exists_prime_lt_and_le_two_mul`) and the finite-averaging lemmas (`Probabilistic.lean`)
to prove Bradač (2026), Theorem 1 (`arXiv:2605.28793`):
for every fixed `s ≥ 3`, there exists `C > 0` such that eventually as `k → ∞`,
`R(s, k) ≥ C * k ^ (s - 1) / (log k) ^ (2 * s - 4)`.
In particular, this resolves Erdős Problem #986 (`JSP-000819`).
-/

@[expose] public section

open Filter

namespace JSP000819

/-- Auxiliary growth bound: for any `A > 0` and `m : ℕ`, eventually `(Real.log k) ^ m ≤ k / A`
(equivalently `A * (Real.log k) ^ m ≤ k`), proved directly from `isLittleO_log_rpow_atTop`. -/
private lemma eventually_mul_log_pow_le_rpow (A : ℝ) (hA : 0 < A) (m : ℕ) (α : ℝ) (hα : 0 < α) :
    ∀ᶠ (k : ℕ) in atTop, A * (Real.log (k : ℝ)) ^ m ≤ (k : ℝ) ^ α := by
  by_cases hm : m = 0
  · subst hm
    simp only [pow_zero, mul_one]
    have h_tend : Tendsto (fun k : ℕ => (k : ℝ) ^ α) atTop atTop :=
      (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
    exact (h_tend.eventually_ge_atTop A)
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have h_rpow : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ (α / (m : ℝ))) :=
      isLittleO_log_rpow_atTop (div_pos hα hm_pos)
    have h_ev := h_rpow.bound (show (0 : ℝ) < A ^ (-(1 : ℝ) / (m : ℝ)) by positivity)
    have h_nat := tendsto_natCast_atTop_atTop.eventually h_ev
    filter_upwards [h_nat, eventually_ge_atTop (2 : ℕ)] with k hk hk2
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hlog_nonneg : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
    have hnorm : Real.log (k : ℝ) ≤ A ^ (-(1 : ℝ) / (m : ℝ)) * (k : ℝ) ^ (α / (m : ℝ)) := by
      have h1 : ‖Real.log (k : ℝ)‖ = Real.log (k : ℝ) := by
        rw [Real.norm_eq_abs, abs_of_nonneg hlog_nonneg]
      have h2 : ‖(k : ℝ) ^ (α / (m : ℝ))‖ = (k : ℝ) ^ (α / (m : ℝ)) := by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hk_pos.le _)]
      simpa [h1, h2] using hk
    have hpow := pow_le_pow_left₀ hlog_nonneg hnorm m
    rw [mul_pow] at hpow
    have hA_pow : (A ^ (-(1 : ℝ) / (m : ℝ))) ^ m = A⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le]
      have hcancel : (-(1 : ℝ) / (m : ℝ)) * (m : ℝ) = -1 := by field_simp [hm_pos.ne']
      rw [hcancel, Real.rpow_neg_one]
    have hk_pow : ((k : ℝ) ^ (α / (m : ℝ))) ^ m = (k : ℝ) ^ α := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]
      have hcancel : (α / (m : ℝ)) * (m : ℝ) = α := by field_simp [hm_pos.ne']
      rw [hcancel]
    rw [hA_pow, hk_pow] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow hA.le
    rwa [← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul] at hmul

/-- **Bradač (2026), Theorem 1 (`arXiv:2605.28793`)**:
For every fixed `s ≥ 3`, there exists a constant `C > 0` such that for all sufficiently large `k`,
`R(s, k) ≥ C * k ^ (s - 1) / (log k) ^ (2 * s - 4)`. -/
theorem bradac_2026_theorem (s : ℕ) (hs : 3 ≤ s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ (k : ℕ) in atTop,
        (classicalRamsey s k : ℝ) ≥
          C * (k : ℝ) ^ (s - 1) / (Real.log (k : ℝ)) ^ ((2 * s - 4 : ℕ) : ℝ) := by
  let t : ℕ := s - 1
  have ht2 : 2 ≤ t := by omega
  have ht1 : 1 ≤ t := by omega
  have hts : t + 1 = s := by omega
  have ht_sub : t - 1 = s - 2 := by omega
  obtain ⟨C₀, hC₀_ge2, hC₀⟩ := fwi_DStar_bound t ht2
  have hC₀_pos : 0 < C₀ := by linarith
  let c₁ : ℝ := 1 / (Real.exp 1 * C₀ * (2 * C₀) ^ (s - 2))
  have hc₁_pos : 0 < c₁ := by positivity
  refine ⟨c₁ / 2, by positivity, ?_⟩
  -- Asymptotic thresholds on `k`:
  -- (1) `k ≥ 2 * C₀ * (C₀ + 2) * (log k)^2` so that `m = ⌊k / (2 C₀ (log k)^2)⌋ ≥ C₀ + 1`
  have hev1 : ∀ᶠ (k : ℕ) in atTop,
      (2 * C₀ * (C₀ + 2)) * (Real.log (k : ℝ)) ^ 2 ≤ (k : ℝ) := by
    have h := eventually_mul_log_pow_le_rpow (2 * C₀ * (C₀ + 2)) (by positivity) 2 1 one_pos
    filter_upwards [h] with k hk
    simpa [Real.rpow_one] using hk
  -- (2) `4 * C₀^2 * (log k)^4 ≤ k` so that `q^2 ≥ k` (hence `p ≤ 1`)
  have hev2 : ∀ᶠ (k : ℕ) in atTop,
      (4 * C₀ ^ 2) * (Real.log (k : ℝ)) ^ 4 ≤ (k : ℝ) := by
    have h := eventually_mul_log_pow_le_rpow (4 * C₀ ^ 2) (by positivity) 4 1 one_pos
    filter_upwards [h] with k hk
    simpa [Real.rpow_one] using hk
  -- (3) `(2 / c₁) * (log k)^(2s - 4) ≤ k^(s - 1)` so that `1 ≤ (c₁ / 2) * k^(s-1) / (log k)^(2s-4)`
  have hev3 : ∀ᶠ (k : ℕ) in atTop,
      (2 / c₁) * (Real.log (k : ℝ)) ^ (2 * s - 4) ≤ (k : ℝ) ^ (s - 1) := by
    have hs1_pos : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) := by
      have : 1 ≤ s - 1 := by omega
      positivity
    have h := eventually_mul_log_pow_le_rpow (2 / c₁) (by positivity) (2 * s - 4)
      ((s - 1 : ℕ) : ℝ) hs1_pos
    filter_upwards [h] with k hk
    simpa [Real.rpow_natCast] using hk
  filter_upwards [hev1, hev2, hev3, eventually_ge_atTop (3 : ℕ)] with k hk1 hk2 hk3 hk_ge3
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (k : ℝ) := by
    have hexp : Real.exp 1 ≤ (k : ℝ) := by
      have hlt : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have hk3' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge3
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (k : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
  -- Choose `m = ⌊k / (2 C₀ (log k)^2)⌋` and a prime `q ∈ (m, 2m]` via Bertrand's postulate.
  let denom : ℝ := 2 * C₀ * (Real.log (k : ℝ)) ^ 2
  have hdenom_pos : 0 < denom := by positivity
  let m : ℕ := Nat.floor ((k : ℝ) / denom)
  have hm_ge_real : C₀ + 2 ≤ (k : ℝ) / denom := by
    rw [le_div_iff₀ hdenom_pos]
    linarith
  have hm_ge_C₀ : C₀ + 1 ≤ (m : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((k : ℝ) / denom)
    linarith
  have hm_ne_zero : m ≠ 0 := by
    intro h0
    rw [h0] at hm_ge_C₀
    simp only [Nat.cast_zero] at hm_ge_C₀
    linarith
  obtain ⟨q, hq_prime, hm_lt_q, hq_le_2m⟩ := Nat.exists_prime_lt_and_le_two_mul m hm_ne_zero
  have : Fact q.Prime := ⟨hq_prime⟩
  have hq_ge2 : 2 ≤ q := hq_prime.two_le
  have hq_gt_real : (k : ℝ) / denom < (q : ℝ) := by
    have hlt1 : (k : ℝ) / denom < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlt2 : (m : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hm_lt_q
    linarith
  have hq_ge_C₀ : C₀ ≤ (q : ℝ) := by
    have hlt2 : (m : ℝ) ≤ (q : ℝ) := by exact_mod_cast hm_lt_q.le
    linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hq_le_real : (q : ℝ) ≤ (k : ℝ) / (C₀ * (Real.log (k : ℝ)) ^ 2) := by
    have h1 : (q : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hq_le_2m
    have h2 : (m : ℝ) ≤ (k : ℝ) / denom := Nat.floor_le (div_nonneg hk_pos.le hdenom_pos.le)
    have h3 : 2 * ((k : ℝ) / denom) = (k : ℝ) / (C₀ * (Real.log (k : ℝ)) ^ 2) := by
      dsimp only [denom]
      field_simp [hC₀_pos.ne', hlog_pos.ne']
    linarith
  have hq_le_k : (q : ℝ) ≤ (k : ℝ) := by
    have hden_ge1 : (1 : ℝ) ≤ C₀ * (Real.log (k : ℝ)) ^ 2 := by nlinarith
    have hdiv_le : (k : ℝ) / (C₀ * (Real.log (k : ℝ)) ^ 2) ≤ (k : ℝ) :=
      div_le_self hk_pos.le hden_ge1
    linarith
  have hlogq_le_logk : Real.log (q : ℝ) ≤ Real.log (k : ℝ) :=
    Real.log_le_log hq_pos hq_le_k
  have hlogq_nonneg : 0 ≤ Real.log (q : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
  have hk_ge_thresh : C₀ * (q : ℝ) * (Real.log (q : ℝ)) ^ 2 ≤ (k : ℝ) := by
    have h1 : (Real.log (q : ℝ)) ^ 2 ≤ (Real.log (k : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlogq_nonneg hlogq_le_logk 2
    have h2 : C₀ * (q : ℝ) * (Real.log (q : ℝ)) ^ 2 ≤
        C₀ * (q : ℝ) * (Real.log (k : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : C₀ * (q : ℝ) * (Real.log (k : ℝ)) ^ 2 ≤ (k : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hq_le_real
        (show 0 ≤ C₀ * (Real.log (k : ℝ)) ^ 2 by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at hmul
      linarith
    linarith
  -- Step 1: Bound `fwi (@DStarArc t q) k` via Bradač Lemma 2.11 (`fwi_DStar_bound`).
  have hfwi : (fwi (@DStarArc t q) k : ℝ) ≤ (C₀ * (q : ℝ) ^ t) ^ k :=
    hC₀ q hq_ge_C₀ k hk_ge_thresh
  -- Step 2: Obtain a `K_s`-free graph on `DStarVert t q` via Bradač Lemma 2.2.
  have hTfree : IsTransitiveTournamentFree (@DStarArc t q) s := by
    rw [← hts]
    exact DStar_T_free t q
  obtain ⟨G, hG_free, hG_ind⟩ :=
    exists_cliqueFree_of_T_free (@DStarArc t q) s k (by omega) hTfree
  -- Step 3: Sample with probability `p = k / (e * C₀ * q^t)` via Bradač Lemma 2.3.
  let B : ℝ := Real.exp 1 * C₀ * (q : ℝ) ^ t
  have hB_pos : 0 < B := by positivity
  let p : ℝ := (k : ℝ) / B
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    dsimp only [p, B]
    rw [div_le_one hB_pos]
    -- Since `q > k / (2 C₀ (log k)^2)` and `4 C₀^2 (log k)^4 ≤ k`, we have `q^2 ≥ k`.
    have hq2_ge_k : (k : ℝ) ≤ (q : ℝ) ^ 2 := by
      have hsq : ((k : ℝ) / denom) ^ 2 ≤ (q : ℝ) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg hk_pos.le hdenom_pos.le) hq_gt_real.le 2
      have hdenom2 : denom ^ 2 = 4 * C₀ ^ 2 * (Real.log (k : ℝ)) ^ 4 := by
        dsimp only [denom]; ring
      have hfrac : (k : ℝ) ≤ ((k : ℝ) / denom) ^ 2 := by
        rw [div_pow, le_div_iff₀ (pow_pos hdenom_pos 2), hdenom2]
        nlinarith
      linarith
    have hqt_ge_q2 : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ t :=
      pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ q by omega)) ht2
    have heC_ge1 : (1 : ℝ) ≤ Real.exp 1 * C₀ := by
      have : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      nlinarith
    calc (k : ℝ) = 1 * (k : ℝ) := (one_mul _).symm
      _ ≤ (Real.exp 1 * C₀) * (q : ℝ) ^ t :=
        mul_le_mul heC_ge1 (hq2_ge_k.trans hqt_ge_q2) hk_pos.le (by positivity)
  have hind_bound : p ^ k * (indepCount G k : ℝ) ≤ 1 := by
    have h1 : (indepCount G k : ℝ) ≤ (Real.exp 1 / (k : ℝ)) ^ k * (C₀ * (q : ℝ) ^ t) ^ k :=
      hG_ind.trans (mul_le_mul_of_nonneg_left hfwi (by positivity))
    have h2 : (Real.exp 1 / (k : ℝ)) ^ k * (C₀ * (q : ℝ) ^ t) ^ k = (B / (k : ℝ)) ^ k := by
      rw [← mul_pow]
      congr 1
      dsimp only [B]
      field_simp [hk_pos.ne']
    rw [h2] at h1
    have h3 : p ^ k * (B / (k : ℝ)) ^ k = 1 := by
      rw [← mul_pow]
      have hmul : p * (B / (k : ℝ)) = 1 := by
        dsimp only [p]
        field_simp [hB_pos.ne', hk_pos.ne']
      rw [hmul, one_pow]
    calc p ^ k * (indepCount G k : ℝ)
        ≤ p ^ k * (B / (k : ℝ)) ^ k := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 := h3
  have hram := ramsey_lower_of_indep_count G s k (by omega) hG_free p hp0 hp1 hind_bound
  -- Step 4: Lower bound `p * |V(D*)| - 1`.
  have hcard_ge : (q : ℝ) ^ t * (q : ℝ) ^ (t - 1) ≤ (Fintype.card (DStarVert t q) : ℝ) := by
    rw [card_DStarVert_eq]
    have hpg1 : q ^ t ≤ pgCard t q := (pgCard_bounds hq_ge2).1
    have hpg2 : q ^ (t - 1) ≤ pgDeg t q := (pgDeg_bounds ht1 hq_ge2).1
    exact_mod_cast Nat.mul_le_mul hpg1 hpg2
  have hpn_ge : (k : ℝ) * (q : ℝ) ^ (s - 2) / (Real.exp 1 * C₀) ≤
      p * (Fintype.card (DStarVert t q) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hcard_ge hp0
    have hsimp : p * ((q : ℝ) ^ t * (q : ℝ) ^ (t - 1)) =
        (k : ℝ) * (q : ℝ) ^ (s - 2) / (Real.exp 1 * C₀) := by
      dsimp only [p, B]
      rw [ht_sub]
      field_simp [hC₀_pos.ne', (Real.exp_pos 1).ne', (pow_pos hq_pos t).ne']
    linarith
  have hqpow_ge : ((k : ℝ) / denom) ^ (s - 2) ≤ (q : ℝ) ^ (s - 2) :=
    pow_le_pow_left₀ (div_nonneg hk_pos.le hdenom_pos.le) hq_gt_real.le (s - 2)
  have hmain_ge : c₁ * (k : ℝ) ^ (s - 1) / (Real.log (k : ℝ)) ^ (2 * s - 4) ≤
      (k : ℝ) * (q : ℝ) ^ (s - 2) / (Real.exp 1 * C₀) := by
    have h1 : (k : ℝ) * ((k : ℝ) / denom) ^ (s - 2) / (Real.exp 1 * C₀) ≤
        (k : ℝ) * (q : ℝ) ^ (s - 2) / (Real.exp 1 * C₀) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hqpow_ge hk_pos.le
    have h2 : c₁ * (k : ℝ) ^ (s - 1) / (Real.log (k : ℝ)) ^ (2 * s - 4) =
        (k : ℝ) * ((k : ℝ) / denom) ^ (s - 2) / (Real.exp 1 * C₀) := by
      have hexp1 : (k : ℝ) * (k : ℝ) ^ (s - 2) = (k : ℝ) ^ (s - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      have hexp2 : 2 * (s - 2) = 2 * s - 4 := by omega
      have hden_pow : denom ^ (s - 2) = (2 * C₀) ^ (s - 2) * (Real.log (k : ℝ)) ^ (2 * s - 4) := by
        dsimp only [denom]
        rw [mul_pow, ← pow_mul, hexp2]
      dsimp only [c₁]
      rw [div_pow, hden_pow]
      have hden_ne : (Real.log (k : ℝ)) ^ (2 * s - 4) ≠ 0 := by positivity
      have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      have h2C_ne : (2 * C₀) ^ (s - 2) ≠ 0 := by positivity
      field_simp [hden_ne, he_ne, hC₀_pos.ne', h2C_ne]
      linarith [hexp1]
    linarith
  have hone_le : (1 : ℝ) ≤ (c₁ / 2) * (k : ℝ) ^ (s - 1) / (Real.log (k : ℝ)) ^ (2 * s - 4) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hk3 (show 0 ≤ c₁ / 2 by positivity)
    have hcancel : c₁ / 2 * (2 / c₁ * (Real.log (k : ℝ)) ^ (2 * s - 4)) =
        (Real.log (k : ℝ)) ^ (2 * s - 4) := by
      field_simp [hc₁_pos.ne']
    linarith
  have hrpow_eq : (Real.log (k : ℝ)) ^ ((2 * s - 4 : ℕ) : ℝ) =
      (Real.log (k : ℝ)) ^ (2 * s - 4) := Real.rpow_natCast _ _
  rw [hrpow_eq]
  have hhalf : (c₁ / 2) * (k : ℝ) ^ (s - 1) / (Real.log (k : ℝ)) ^ (2 * s - 4) =
      c₁ * (k : ℝ) ^ (s - 1) / (Real.log (k : ℝ)) ^ (2 * s - 4) -
      (c₁ / 2) * (k : ℝ) ^ (s - 1) / (Real.log (k : ℝ)) ^ (2 * s - 4) := by ring
  linarith

/-- **Erdős Problem #986 (`JSP-000819`)**:
For every `s ≥ 3`, there exist constants `c > 0` and `C > 0` such that for all sufficiently large `k`,
`R(s, k) ≥ C * k ^ (s - 1) / (log k) ^ c`.
Statement matches `FormalConjectures.ErdosProblems.986.erdos_986`. -/
theorem erdos_986 :
    ∀ (s : ℕ), 3 ≤ s →
      ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧
        ∀ᶠ (k : ℕ) in atTop,
          (classicalRamsey s k : ℝ) ≥
            C * (k : ℝ) ^ (s - 1) / (Real.log (k : ℝ)) ^ c := by
  intro s hs
  obtain ⟨C, hC, hev⟩ := bradac_2026_theorem s hs
  have hc_pos : (0 : ℝ) < ((2 * s - 4 : ℕ) : ℝ) := by
    have : 2 ≤ 2 * s - 4 := by omega
    positivity
  exact ⟨((2 * s - 4 : ℕ) : ℝ), C, hc_pos, hC, hev⟩

end JSP000819
