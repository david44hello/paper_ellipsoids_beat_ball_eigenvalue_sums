-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import Drum.Proofs.Variational
public import DrumShape.Proofs.RankBlocks

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
namespace DrumShape

open Records
open scoped ENNReal

variable {d : ℕ}

/-! ## 1. Cited `Means` hypotheses for Section 13 persistence -/

/-- Cited bound `Means Theorem 8.1`: `F_0(E) ≤ 32 D_U((d + 2) / (12 E))` for every `E > 0`. -/
def MeansCountLossBound (U : Set (Euc d)) : Prop :=
  ∀ E : ℝ, 0 < E → deficit U 0 E ≤ 32 * loss U (((d : ℝ) + 2) / (12 * E))

/-- Cited bound `Means Theorem 3.2`: `D_U((d + 2) / (12 E)) ≤ F_1(E)` for every `E > 0`. -/
def MeansOrderOneLossBound (U : Set (Euc d)) : Prop :=
  ∀ E : ℝ, 0 < E → loss U (((d : ℝ) + 2) / (12 * E)) ≤ deficit U 1 E

/-- Application of the `Means` count and loss bounds together with variational scaling
`Drum.loss_ratio`: for `0 < t ≤ E`, `F_0(t) ≤ 32 F_1(E) / (t / E)`. -/
theorem deficit_zero_le_div_ratio {U : Set (Euc d)}
    (h81 : MeansCountLossBound U) (h32 : MeansOrderOneLossBound U)
    {t E : ℝ} (ht : 0 < t) (htE : t ≤ E) :
    deficit U 0 t ≤ 32 * deficit U 1 E / (t / E) := by
  have hE : 0 < E := ht.trans_le htE
  have hs : 0 < ((d : ℝ) + 2) / (12 * E) := by positivity
  have hst : ((d : ℝ) + 2) / (12 * E) ≤ ((d : ℝ) + 2) / (12 * t) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hscale := loss_ratio U hs hst
  have hrat : (((d : ℝ) + 2) / (12 * t)) / (((d : ℝ) + 2) / (12 * E)) = E / t := by
    have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
    field_simp [ht.ne', hE.ne', hd2.ne']
  rw [hrat] at hscale
  calc deficit U 0 t
      ≤ 32 * loss U (((d : ℝ) + 2) / (12 * t)) := h81 t ht
    _ ≤ 32 * ((E / t) * loss U (((d : ℝ) + 2) / (12 * E))) := by linarith
    _ ≤ 32 * ((E / t) * deficit U 1 E) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (h32 E hE) (by positivity)) (by norm_num)
    _ = 32 * deficit U 1 E / (t / E) := by field_simp [ht.ne', hE.ne']

/-! ## 2. Gamma log-convexity and Weyl constant monotonicity -/

/-- Log-convexity cross-product inequality for `Real.Gamma`:
for `0 < u ≤ v` and `0 ≤ δ`, `Γ(u + δ) Γ(v) ≤ Γ(u) Γ(v + δ)`. -/
theorem gamma_mul_le_mul {u v δ : ℝ} (hu : 0 < u) (huv : u ≤ v) (hδ : 0 ≤ δ) :
    Real.Gamma (u + δ) * Real.Gamma v ≤ Real.Gamma u * Real.Gamma (v + δ) := by
  rcases huv.eq_or_lt with rfl | hlt
  · exact le_of_eq (mul_comm _ _)
  · rcases hδ.eq_or_lt with rfl | hδpos
    · simp
    · have hvu : 0 < v - u := sub_pos.mpr hlt
      have hvδ : 0 < v + δ := by linarith
      let Δ : ℝ := (v - u) + δ
      have hΔ : 0 < Δ := add_pos hvu hδpos
      let p : ℝ := (v - u) / Δ
      let q : ℝ := δ / Δ
      have hp : 0 < p := div_pos hvu hΔ
      have hq : 0 < q := div_pos hδpos hΔ
      have hpq : p + q = 1 := by dsimp [p, q, Δ]; rw [← add_div, div_self hΔ.ne']
      have hc1 := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hu hvδ hp hq hpq
      have hcomb1 : p * u + q * (v + δ) = u + δ := by
        dsimp [p, q, Δ]; field_simp [hΔ.ne']; ring
      rw [hcomb1] at hc1
      have hc2 := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hu hvδ hq hp (by linarith)
      have hcomb2 : q * u + p * (v + δ) = v := by
        dsimp [p, q, Δ]; field_simp [hΔ.ne']; ring
      rw [hcomb2] at hc2
      have hGu : 0 < Real.Gamma u := Real.Gamma_pos_of_pos hu
      have hGv : 0 < Real.Gamma v := Real.Gamma_pos_of_pos (hu.trans hlt)
      have hGvδ : 0 < Real.Gamma (v + δ) := Real.Gamma_pos_of_pos hvδ
      calc Real.Gamma (u + δ) * Real.Gamma v
          ≤ (Real.Gamma u ^ p * Real.Gamma (v + δ) ^ q) *
              (Real.Gamma u ^ q * Real.Gamma (v + δ) ^ p) :=
            mul_le_mul hc1 hc2 hGv.le (by positivity)
        _ = (Real.Gamma u ^ p * Real.Gamma u ^ q) *
              (Real.Gamma (v + δ) ^ q * Real.Gamma (v + δ) ^ p) := by ring
        _ = Real.Gamma u ^ (p + q) * Real.Gamma (v + δ) ^ (q + p) := by
            rw [← Real.rpow_add hGu, ← Real.rpow_add hGvδ]
        _ = Real.Gamma u * Real.Gamma (v + δ) := by
            rw [hpq, show q + p = (1 : ℝ) by linarith, Real.rpow_one, Real.rpow_one]

/-- `weylConst σ m = L_{σ, m}` is nonincreasing in `σ ≥ 0`. -/
theorem weylConst_anti {σ₁ σ₂ : ℝ} (h1 : 0 ≤ σ₁) (h12 : σ₁ ≤ σ₂) (m : ℕ) :
    weylConst σ₂ m ≤ weylConst σ₁ m := by
  unfold weylConst
  have hpi : 0 < (4 * Real.pi) ^ ((m : ℝ) / 2) := by positivity
  have hG1 : 0 < Real.Gamma (1 + σ₁ + (m : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hG2 : 0 < Real.Gamma (1 + σ₂ + (m : ℝ) / 2) :=
    Real.Gamma_pos_of_pos (by linarith [h1, h12, (show (0 : ℝ) ≤ (m : ℝ) / 2 by positivity)])
  rw [div_le_div_iff₀ (mul_pos hpi hG2) (mul_pos hpi hG1)]
  have hgam := gamma_mul_le_mul (u := 1 + σ₁) (v := 1 + σ₁ + (m : ℝ) / 2) (δ := σ₂ - σ₁)
    (by linarith) (by linarith [show (0 : ℝ) ≤ (m : ℝ) / 2 by positivity]) (sub_nonneg.mpr h12)
  have heq1 : 1 + σ₁ + (σ₂ - σ₁) = 1 + σ₂ := by ring
  have heq2 : 1 + σ₁ + (m : ℝ) / 2 + (σ₂ - σ₁) = 1 + σ₂ + (m : ℝ) / 2 := by ring
  rw [heq1, heq2] at hgam
  nlinarith

/-- `A_0 ≤ A_σ` (`surfaceRatio 0 d ≤ surfaceRatio σ d`) for `1 ≤ d` and `0 ≤ σ`. -/
theorem surfaceRatio_zero_le (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 ≤ σ) :
    surfaceRatio 0 d ≤ surfaceRatio σ d := by
  have hformula : ∀ τ : ℝ, 0 ≤ τ →
      surfaceRatio τ d =
        (4 * Real.pi) ^ (1 / 2 : ℝ) * Real.Gamma (1 + τ + (d : ℝ) / 2) /
          (4 * Real.Gamma (1 + τ + ((d - 1 : ℕ) : ℝ) / 2)) := by
    intro τ hτ
    unfold surfaceRatio weylConst
    have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simp [Nat.cast_sub hd]
    have h4pi : (0 : ℝ) < 4 * Real.pi := by positivity
    have hpow : (4 * Real.pi) ^ ((d : ℝ) / 2) =
        (4 * Real.pi) ^ (((d - 1 : ℕ) : ℝ) / 2) * (4 * Real.pi) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add h4pi, hd1]
      congr 1; ring
    have hGt : 0 < Real.Gamma (1 + τ) := Real.Gamma_pos_of_pos (by positivity)
    have hGd : 0 < Real.Gamma (1 + τ + (d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hGd1 : 0 < Real.Gamma (1 + τ + ((d - 1 : ℕ) : ℝ) / 2) :=
      Real.Gamma_pos_of_pos (by positivity)
    have hpi1 : 0 < (4 * Real.pi) ^ (((d - 1 : ℕ) : ℝ) / 2) := by positivity
    rw [hpow]
    field_simp [hGt.ne', hGd.ne', hGd1.ne', hpi1.ne']
  rw [hformula 0 le_rfl, hformula σ hσ]
  have hG0 : 0 < Real.Gamma (1 + 0 + ((d - 1 : ℕ) : ℝ) / 2) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hGs : 0 < Real.Gamma (1 + σ + ((d - 1 : ℕ) : ℝ) / 2) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hpi : 0 < (4 * Real.pi) ^ (1 / 2 : ℝ) := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hle : ((d - 1 : ℕ) : ℝ) / 2 ≤ (d : ℝ) / 2 := by
    have : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
    linarith
  have hgam := gamma_mul_le_mul (u := 1 + ((d - 1 : ℕ) : ℝ) / 2) (v := 1 + (d : ℝ) / 2) (δ := σ)
    (by positivity) (by linarith) hσ
  have heq1 : 1 + ((d - 1 : ℕ) : ℝ) / 2 + σ = 1 + σ + ((d - 1 : ℕ) : ℝ) / 2 := by ring
  have heq2 : 1 + (d : ℝ) / 2 + σ = 1 + σ + (d : ℝ) / 2 := by ring
  have heq3 : 1 + 0 + (d : ℝ) / 2 = 1 + (d : ℝ) / 2 := by ring
  have heq4 : 1 + 0 + ((d - 1 : ℕ) : ℝ) / 2 = 1 + ((d - 1 : ℕ) : ℝ) / 2 := by ring
  rw [heq1, heq2] at hgam
  rw [heq3, heq4]
  nlinarith

/-- `A_1 / A_0 = (ν + 1) / (ν + 1/2) ≤ 4 / 3` for `2 ≤ d` (`ν = d / 2 ≥ 1`). -/
theorem surfaceRatio_one_le_four_thirds_zero (hd : 2 ≤ d) :
    surfaceRatio 1 d ≤ (4 / 3 : ℝ) * surfaceRatio 0 d := by
  have hd1 : 1 ≤ d := by omega
  have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simp [Nat.cast_sub hd1]
  have hw_d := weylConst_zero_eq_mul_one d
  have hw_d1 := weylConst_zero_eq_mul_one (d - 1)
  rw [hd_sub] at hw_d1
  have h1d : 0 < weylConst 1 d := weylConst_pos zero_le_one d
  have h1d1 : 0 < weylConst 1 (d - 1) := weylConst_pos zero_le_one (d - 1)
  have h0d : 0 < weylConst 0 d := weylConst_pos le_rfl d
  unfold surfaceRatio
  rw [hw_d, hw_d1]
  rw [div_le_iff₀ (by positivity)]
  have h_eq : (4 / 3 : ℝ) * ((((d : ℝ) - 1) / 2 + 1) * weylConst 1 (d - 1) /
      (4 * (((d : ℝ) / 2 + 1) * weylConst 1 d))) * (4 * weylConst 1 d) =
      ((4 / 3 : ℝ) * (((d : ℝ) / 2 + 1 / 2) / ((d : ℝ) / 2 + 1))) * weylConst 1 (d - 1) := by
    have hnu1 : (0 : ℝ) < (d : ℝ) / 2 + 1 := by positivity
    field_simp [h1d.ne', hnu1.ne']
    ring
  rw [h_eq]
  have hrat : (1 : ℝ) ≤ (4 / 3 : ℝ) * (((d : ℝ) / 2 + 1 / 2) / ((d : ℝ) / 2 + 1)) := by
    have hnu1 : (0 : ℝ) < (d : ℝ) / 2 + 1 := by positivity
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    rw [mul_div_assoc', le_div_iff₀ hnu1]
    linarith
  nlinarith

/-! ## 3. Concavity / weighted AM-GM power inequalities -/

/-- By weighted AM-GM, `w ^ σ ≤ 1 + σ * (w - 1)` for `0 ≤ w` and `0 ≤ σ ≤ 1`. -/
theorem rpow_le_one_add_mul_sub {w σ : ℝ} (hw : 0 ≤ w) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    w ^ σ ≤ 1 + σ * (w - 1) := by
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hσ0 (sub_nonneg.mpr hσ1) hw zero_le_one
    (add_sub_cancel σ 1)
  rw [Real.one_rpow, mul_one, mul_one] at hamgm
  linarith

/-- For `0 < r ≤ 1` and `0 ≤ σ ≤ 1`, `1 - r ^ σ ≤ σ * (1 - r) / r`. -/
theorem one_sub_rpow_le_div {r σ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    1 - r ^ σ ≤ σ * (1 - r) / r := by
  have hinv := rpow_le_one_add_mul_sub (w := r⁻¹) (by positivity) hσ0 hσ1
  have hrs : 0 < r ^ σ := Real.rpow_pos_of_pos hr0 σ
  have hmul := mul_le_mul_of_nonneg_left hinv hrs.le
  rw [← Real.mul_rpow hr0.le (by positivity), mul_inv_cancel₀ hr0.ne', Real.one_rpow] at hmul
  have hrs_le1 : r ^ σ ≤ 1 := Real.rpow_le_one hr0.le hr1 hσ0
  have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr1
  have hrhs : r ^ σ * (1 + σ * (r⁻¹ - 1)) = r ^ σ + r ^ σ * (σ * (1 - r) / r) := by
    field_simp [hr0.ne']
  rw [hrhs] at hmul
  have hstep : r ^ σ * (σ * (1 - r) / r) ≤ 1 * (σ * (1 - r) / r) :=
    mul_le_mul_of_nonneg_right hrs_le1 (by positivity)
  linarith

/-- Individual eigenvalue rise: for `0 < σ ≤ 1`, `0 < E`, `0 ≤ t ≤ E`, and `0 ≤ lam ≤ t`,
`(E - lam) ^ σ - (t - lam) ^ σ ≥ σ * (1 - t / E) * E ^ σ`. -/
theorem rpow_sub_rpow_ge_of_le {lam t E σ : ℝ} (hlam : 0 ≤ lam) (hlamt : lam ≤ t)
    (htE : t ≤ E) (hE : 0 < E) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    σ * (1 - t / E) * E ^ σ ≤ (E - lam) ^ σ - (t - lam) ^ σ := by
  rcases eq_or_lt_of_le (hlamt.trans htE) with rfl | hlt
  · have ht : t = lam := le_antisymm htE hlamt
    subst ht
    rw [div_self hE.ne', sub_self, mul_zero, zero_mul, sub_self]
  · let b : ℝ := E - lam
    let a : ℝ := t - lam
    have hb : 0 < b := sub_pos.mpr hlt
    have ha : 0 ≤ a := sub_nonneg.mpr hlamt
    have hbE : b ≤ E := by dsimp [b]; linarith
    have hab : b - a = E - t := by dsimp [a, b]; ring
    have hw := rpow_le_one_add_mul_sub (w := a / b) (div_nonneg ha hb.le) hσ0.le hσ1
    have hbs : 0 < b ^ σ := Real.rpow_pos_of_pos hb σ
    have hmul := mul_le_mul_of_nonneg_left hw hbs.le
    rw [← Real.mul_rpow hb.le (div_nonneg ha hb.le), mul_div_cancel₀ _ hb.ne'] at hmul
    have hrhs : b ^ σ * (1 + σ * (a / b - 1)) = b ^ σ - σ * (E - t) * (b ^ σ / b) := by
      rw [← hab]
      field_simp [hb.ne']
      ring
    rw [hrhs] at hmul
    have hpow_b : b ^ σ / b = b ^ (σ - 1) := by
      rw [← Real.rpow_sub_one hb.ne']
    rw [hpow_b] at hmul
    have hpow_ge : E ^ (σ - 1) ≤ b ^ (σ - 1) :=
      Real.rpow_le_rpow_of_nonpos hb hbE (by linarith)
    have hEt : 0 ≤ E - t := sub_nonneg.mpr htE
    have hstep : σ * (E - t) * E ^ (σ - 1) ≤ σ * (E - t) * b ^ (σ - 1) :=
      mul_le_mul_of_nonneg_left hpow_ge (by positivity)
    have hlhs : σ * (1 - t / E) * E ^ σ = σ * (E - t) * E ^ (σ - 1) := by
      have hEs : E ^ σ = E * E ^ (σ - 1) := by
        conv_lhs => rw [show σ = 1 + (σ - 1) by ring]
        rw [Real.rpow_add hE, Real.rpow_one]
      rw [hEs]
      field_simp [hE.ne']
    rw [hlhs]
    linarith

/-! ## 4. Rise of the individual Riesz terms and deficit propagation -/

/-- Summing `rpow_sub_rpow_ge_of_le` over the eigenvalues below `t` (and monotonicity at `σ = 0`):
for `0 ≤ σ ≤ 1` and `0 < t ≤ E`,
`σ * (1 - t / E) * E ^ σ * (dirichletCount U t : ℝ) ≤ riesz U σ E - riesz U σ t`. -/
theorem riesz_sub_ge_count (hd : 1 ≤ d) {U : Set (Euc d)} (hU : IsFiniteVolOpen U)
    {t E σ : ℝ} (ht : 0 < t) (htE : t ≤ E) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    σ * (1 - t / E) * E ^ σ * (dirichletCount U t : ℝ) ≤ riesz U σ E - riesz U σ t := by
  have hE : 0 < E := ht.trans_le htE
  have hUne := nonEmpty_of_isFiniteVolOpen hU
  rcases exists_eig_gt hd hU (E + 1) with ⟨K, hK⟩
  rcases hσ0.eq_or_lt with rfl | hσpos
  · simp only [zero_mul, riesz, ite_true]
    rw [dirichletCount_eq_sum_of_le hUne hK (by linarith : E ≤ E + 1),
      dirichletCount_eq_sum_of_le hUne hK (by linarith : t ≤ E + 1),
      sub_nonneg]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hkt : dirichletEig0 U k ≤ t
    · simp [hkt, hkt.trans htE]
    · by_cases hkE : dirichletEig0 U k ≤ E <;> simp [hkt, hkE]
  · unfold riesz
    rw [ite_eq_right hσpos.ne', ite_eq_right hσpos.ne',
      rieszMean_eq_sum_of_le hUne hσpos hK (by linarith : E ≤ E + 1),
      rieszMean_eq_sum_of_le hUne hσpos hK (by linarith : t ≤ E + 1),
      dirichletCount_eq_sum_of_le hUne hK (by linarith : t ≤ E + 1),
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hkt : dirichletEig0 U k ≤ t
    · rw [ite_eq_left hkt, mul_one,
        max_eq_left (sub_nonneg.mpr (hkt.trans htE)),
        max_eq_left (sub_nonneg.mpr hkt)]
      exact rpow_sub_rpow_ge_of_le (dirichletEig0_nonneg U k) hkt htE hE hσpos hσ1
    · rw [ite_eq_right hkt, mul_zero]
      have hgt : t < dirichletEig0 U k := not_le.mp hkt
      rw [max_eq_right (by linarith only [hgt] : t - dirichletEig0 U k ≤ 0),
        Real.zero_rpow hσpos.ne', sub_zero]
      exact Real.rpow_nonneg (le_max_right _ _) _

/-- Propagation of the normalized deficit from `E` down to `t ≤ E` for `0 ≤ σ ≤ 1`:
with `r = t / E`,
`F_σ(E) - V (1 - r^{ν + σ}) + σ (1 - r) r^ν (V - F_0(t)) ≤ r^{ν + σ} F_σ(t)`. -/
theorem rpow_deficit_ge (hd : 1 ≤ d) {U : Set (Euc d)} (hU : IsFiniteVolOpen U)
    {t E σ : ℝ} (ht : 0 < t) (htE : t ≤ E) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    let r := t / E
    deficit U σ E - vol U * (1 - r ^ ((d : ℝ) / 2 + σ)) +
      σ * (1 - r) * r ^ ((d : ℝ) / 2) * (vol U - deficit U 0 t) ≤
      r ^ ((d : ℝ) / 2 + σ) * deficit U σ t := by
  intro r
  have hE : 0 < E := ht.trans_le htE
  have hr0 : 0 < r := div_pos ht hE
  have hr1 : r ≤ 1 := (div_le_one hE).mpr htE
  have ht_eq : t = r * E := by dsimp [r]; exact (div_mul_cancel₀ t hE.ne').symm
  have hLs_pos : 0 < weylConst σ d := weylConst_pos hσ0 d
  have hL0_pos : 0 < weylConst 0 d := weylConst_pos le_rfl d
  have hLs_le : weylConst σ d ≤ weylConst 0 d := weylConst_anti le_rfl hσ0 d
  have htp : t ^ ((d : ℝ) / 2 + σ) = r ^ ((d : ℝ) / 2 + σ) * E ^ ((d : ℝ) / 2 + σ) := by
    conv_lhs => rw [ht_eq]
    exact Real.mul_rpow hr0.le hE.le
  have htnu : t ^ ((d : ℝ) / 2) = r ^ ((d : ℝ) / 2) * E ^ ((d : ℝ) / 2) := by
    conv_lhs => rw [ht_eq]
    exact Real.mul_rpow hr0.le hE.le
  have hdiff_id : r ^ ((d : ℝ) / 2 + σ) * deficit U σ t -
      (deficit U σ E - vol U * (1 - r ^ ((d : ℝ) / 2 + σ))) =
      (riesz U σ E - riesz U σ t) / (weylConst σ d * E ^ ((d : ℝ) / 2 + σ)) := by
    unfold deficit
    rw [htp]
    have hrp : 0 < r ^ ((d : ℝ) / 2 + σ) := Real.rpow_pos_of_pos hr0 _
    have hEp : 0 < E ^ ((d : ℝ) / 2 + σ) := Real.rpow_pos_of_pos hE _
    field_simp [hLs_pos.ne', hrp.ne', hEp.ne']
    ring
  have hcount_id : r ^ ((d : ℝ) / 2) * (vol U - deficit U 0 t) =
      (dirichletCount U t : ℝ) / (weylConst 0 d * E ^ ((d : ℝ) / 2)) := by
    unfold deficit riesz
    simp only [ite_true, add_zero]
    rw [htnu]
    have hrnu : 0 < r ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hr0 _
    have hEnu : 0 < E ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hE _
    field_simp [hL0_pos.ne', hrnu.ne', hEnu.ne']
    ring
  have hriesz := riesz_sub_ge_count hd hU ht htE hσ0 hσ1
  have hE_split : E ^ ((d : ℝ) / 2 + σ) = E ^ ((d : ℝ) / 2) * E ^ σ := Real.rpow_add hE _ _
  have hEnu_pos : 0 < E ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hE _
  have hEs_pos : 0 < E ^ σ := Real.rpow_pos_of_pos hE _
  have hstep1 : σ * (1 - r) * (dirichletCount U t : ℝ) / (weylConst σ d * E ^ ((d : ℝ) / 2)) ≤
      (riesz U σ E - riesz U σ t) / (weylConst σ d * E ^ ((d : ℝ) / 2 + σ)) := by
    have hdiv := div_le_div_of_nonneg_right hriesz
      (show 0 ≤ weylConst σ d * E ^ ((d : ℝ) / 2 + σ) by positivity)
    refine le_trans ?_ hdiv
    apply le_of_eq
    rw [hE_split]
    dsimp [r]
    field_simp [hLs_pos.ne', hEnu_pos.ne', hEs_pos.ne']
  have hstep2 : σ * (1 - r) * r ^ ((d : ℝ) / 2) * (vol U - deficit U 0 t) ≤
      σ * (1 - r) * (dirichletCount U t : ℝ) / (weylConst σ d * E ^ ((d : ℝ) / 2)) := by
    rw [mul_assoc (σ * (1 - r)), hcount_id, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hLs_pos hEnu_pos)
        (mul_le_mul_of_nonneg_right hLs_le hEnu_pos.le))
      (mul_nonneg hσ0 (sub_nonneg.mpr hr1))
  linarith only [hdiff_id, hstep1, hstep2]

/-! ## 5. Persistence and absorption on `[predict U j, advanced ε κ U j]` -/

/-- Pure real absorption algebra for Section 13 persistence: combines the propagated deficit
inequality at `(σ, t)` with `AllOrdersAt` at `E` to obtain `(ε / 4) S ≤ r^{ν + σ} F_σ(t)`. -/
private theorem persistence_absorb_algebra
    {ε q V Z FE Ft rpow S : ℝ}
    (he0 : 0 < ε) (he1 : ε < 1 / 2) (hq0 : 0 ≤ q) (hq_eps : q ≤ ε / 1024)
    (hV : 0 ≤ V) (hZ : 0 < Z) (hS : 0 ≤ S)
    (hVqS : V * q ≤ S)
    (hsub : rpow * Ft ≥ FE - ((1 - ε / 2) * V * q + 46 * V * q ^ 2 + 32 * q * Z))
    (hat : (1 - ε / 8) * S + Z / 4 ≤ FE) :
    (ε / 4) * S ≤ rpow * Ft := by
  have h32q : 32 * q ≤ 1 / 4 := by linarith only [hq_eps, he1]
  have hZ_abs : 32 * q * Z ≤ Z / 4 := by
    have hm := mul_le_mul_of_nonneg_right h32q hZ.le
    linarith only [hm]
  have hcoeff_nn : 0 ≤ (1 - ε / 2) + 46 * q := by linarith only [he1, hq0]
  have hcoeff_le : (1 - ε / 2) + 46 * q ≤ 1 - 3 * ε / 8 := by linarith only [hq_eps, he0]
  have hVq_comb : (1 - ε / 2) * V * q + 46 * V * q ^ 2 ≤ (1 - 3 * ε / 8) * S := by
    calc (1 - ε / 2) * V * q + 46 * V * q ^ 2
        = ((1 - ε / 2) + 46 * q) * (V * q) := by ring
      _ ≤ ((1 - ε / 2) + 46 * q) * S := mul_le_mul_of_nonneg_left hVqS hcoeff_nn
      _ ≤ (1 - 3 * ε / 8) * S := mul_le_mul_of_nonneg_right hcoeff_le hS
  have _ := hV
  linarith only [hsub, hat, hZ_abs, hVq_comb]

/-- Estimate (13.6) along the entire segment `[predict U j, advanced ε κ U j]`:
for `0 ≤ σ ≤ 1`, `(ε / 8) * A_σ * (κ Σ) / √t ≤ F_σ(t)`. -/
theorem deficit_ge_on_segment (hd : 2 ≤ d) (hA : AreaScaling d) (hp : 0 < ballArea d)
    {U : Set (Euc d)} (hU : IsFiniteVolOpen U)
    (h81 : MeansCountLossBound U) (h32 : MeansOrderOneLossBound U)
    {ε κ z : ℝ} (he : ε ∈ Ioo (0 : ℝ) (1 / 2)) (hk : κ ∈ Icc (1 : ℝ) 2)
    (hz : 0 < z) (hq : κ * boundaryShift U z ∈ Icc (0 : ℝ) (ε / 1024))
    (hs : 0 < Z ε U κ (predict U z)) (ho : AllOrdersAt ε U κ (predict U z))
    {j : ℕ} (hj : (j : ℝ) ∈ Icc (lowerRank ε z (κ * boundaryShift U z))
      (upperRank ε z (κ * boundaryShift U z)))
    {t : ℝ} (ht : t ∈ Icc (predict U j) (advanced ε κ U j))
    {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    (ε / 8) * surfaceRatio σ d * scaledPerim U κ / Real.sqrt t ≤ deficit U σ t := by
  have hd1 : 1 ≤ d := by omega
  have hk0 : 0 ≤ κ := zero_le_one.trans hk.1
  have hq0 : 0 ≤ κ * boundaryShift U z := hq.1
  have hq_eps : κ * boundaryShift U z ≤ ε / 1024 := hq.2
  have h1e2_nn : 0 ≤ 1 - ε / 2 := by linarith only [he.2]
  have h1e2_le1 : 1 - ε / 2 ≤ 1 := by linarith only [he.1]
  have hq_small : (1 - ε / 2) * (κ * boundaryShift U z) ≤ 1 / 2 := by
    calc (1 - ε / 2) * (κ * boundaryShift U z)
        ≤ 1 * (ε / 1024) := mul_le_mul h1e2_le1 hq_eps hq0 zero_le_one
      _ ≤ 1 / 2 := by linarith only [he.2]
  have hlo_pos : 0 < lowerRank ε z (κ * boundaryShift U z) := by
    unfold lowerRank
    exact mul_pos hz (by linarith only [hq_small])
  have hj_pos : 0 < (j : ℝ) := hlo_pos.trans_le hj.1
  have hE : 0 < predict U z := predict_pos hU hz
  have ht_pos : 0 < t := (predict_pos hU hj_pos).trans_le ht.1
  have hadv_le : advanced ε κ U j ≤ predict U z :=
    advance_to_record hd hA hp hU he hk0 hz hq0 hj_pos hj.2
  have htE : t ≤ predict U z := ht.2.trans hadv_le
  have hr0 : 0 < t / predict U z := div_pos ht_pos hE
  have hr1 : t / predict U z ≤ 1 := (div_le_one hE).mpr htE
  -- Bound `1 - (t / E)^{d/2} ≤ (1 - ε / 2) * q` via `predict U j ≤ t`.
  have hu_le : 1 - (t / predict U z) ^ ((d : ℝ) / 2) ≤
      (1 - ε / 2) * (κ * boundaryShift U z) := by
    have hjE : (predict U j) ^ ((d : ℝ) / 2) ≤ t ^ ((d : ℝ) / 2) :=
      Real.rpow_le_rpow (predict_pos hU hj_pos).le ht.1 (by positivity)
    rw [predict_rpow_nu hd1 hU hj_pos.le] at hjE
    have hEnu := predict_rpow_nu hd1 hU hz.le
    have hrnu : (t / predict U z) ^ ((d : ℝ) / 2) =
        t ^ ((d : ℝ) / 2) / (predict U z) ^ ((d : ℝ) / 2) :=
      Real.div_rpow ht_pos.le hE.le _
    have hL0_pos : 0 < weylConst 0 d := weylConst_pos le_rfl d
    have hV_pos : 0 < vol U := hU.vol_pos
    have hjz : (j : ℝ) / z ≤ (t / predict U z) ^ ((d : ℝ) / 2) := by
      rw [hrnu]
      have hdiv := div_le_div_of_nonneg_right hjE
        (Real.rpow_pos_of_pos hE ((d : ℝ) / 2)).le
      refine le_trans ?_ hdiv
      apply le_of_eq
      rw [hEnu]
      field_simp [hz.ne', hL0_pos.ne', hV_pos.ne']
    have hlo_div : 1 - (1 - ε / 2) * (κ * boundaryShift U z) ≤ (j : ℝ) / z := by
      rw [le_div_iff₀ hz]
      have hj1 := hj.1
      unfold lowerRank at hj1
      linarith only [hj1]
    linarith only [hjz, hlo_div]
  -- Since `d ≥ 2`, `(t / E)^{d/2} ≤ t / E`, hence `1 - t / E ≤ u ≤ q`.
  have hrnu_le_r : (t / predict U z) ^ ((d : ℝ) / 2) ≤ t / predict U z := by
    have hexp : (d : ℝ) / 2 = 1 + ((d : ℝ) / 2 - 1) := by ring
    have hd2 : (0 : ℝ) ≤ (d : ℝ) / 2 - 1 := by
      have h2d : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith only [h2d]
    rw [hexp, Real.rpow_add hr0, Real.rpow_one]
    exact mul_le_of_le_one_right hr0.le (Real.rpow_le_one hr0.le hr1 hd2)
  have h1r_le_u : 1 - t / predict U z ≤ 1 - (t / predict U z) ^ ((d : ℝ) / 2) := by
    linarith only [hrnu_le_r]
  have hu_le_q : 1 - (t / predict U z) ^ ((d : ℝ) / 2) ≤ κ * boundaryShift U z :=
    hu_le.trans (mul_le_of_le_one_left hq0 h1e2_le1)
  have h1r_le_q : 1 - t / predict U z ≤ κ * boundaryShift U z := h1r_le_u.trans hu_le_q
  have h1r_nn : 0 ≤ 1 - t / predict U z := sub_nonneg.mpr hr1
  have hrnu_div_r : (t / predict U z) ^ ((d : ℝ) / 2) / (t / predict U z) ≤ 1 :=
    (div_le_one hr0).mpr hrnu_le_r
  have hsig_ratio_le1 : σ * ((t / predict U z) ^ ((d : ℝ) / 2) / (t / predict U z)) ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hσ.2 hrnu_div_r (by positivity) zero_le_one
  -- Apply `rpow_deficit_ge` and bound the subtracted terms.
  have hprop := rpow_deficit_ge hd1 hU ht_pos htE hσ.1 hσ.2
  dsimp only at hprop
  have hV_pos : 0 < vol U := hU.vol_pos
  have hterm_quad : vol U * (t / predict U z) ^ ((d : ℝ) / 2) *
      ((1 - (t / predict U z) ^ σ) - σ * (1 - t / predict U z)) ≤
      2 * vol U * (κ * boundaryShift U z) ^ 2 := by
    have h1rs := one_sub_rpow_le_div hr0 hr1 hσ.1 hσ.2
    have hsub : (1 - (t / predict U z) ^ σ) - σ * (1 - t / predict U z) ≤
        σ * (1 - t / predict U z) * ((1 - t / predict U z) / (t / predict U z)) := by
      have heq : σ * (1 - t / predict U z) / (t / predict U z) - σ * (1 - t / predict U z) =
          σ * (1 - t / predict U z) * ((1 - t / predict U z) / (t / predict U z)) := by
        field_simp [hr0.ne']
      linarith only [h1rs, heq]
    have hrnu_pos : 0 ≤ vol U * (t / predict U z) ^ ((d : ℝ) / 2) :=
      mul_nonneg hV_pos.le (Real.rpow_nonneg hr0.le _)
    have hsq : (1 - t / predict U z) ^ 2 ≤ (κ * boundaryShift U z) ^ 2 :=
      pow_le_pow_left₀ h1r_nn h1r_le_q 2
    have hinner : σ * ((t / predict U z) ^ ((d : ℝ) / 2) / (t / predict U z)) *
        (1 - t / predict U z) ^ 2 ≤ (κ * boundaryShift U z) ^ 2 := by
      simpa only [one_mul] using mul_le_mul hsig_ratio_le1 hsq (sq_nonneg _) zero_le_one
    calc vol U * (t / predict U z) ^ ((d : ℝ) / 2) *
          ((1 - (t / predict U z) ^ σ) - σ * (1 - t / predict U z))
        ≤ vol U * (t / predict U z) ^ ((d : ℝ) / 2) *
          (σ * (1 - t / predict U z) * ((1 - t / predict U z) / (t / predict U z))) :=
          mul_le_mul_of_nonneg_left hsub hrnu_pos
      _ = vol U * (σ * ((t / predict U z) ^ ((d : ℝ) / 2) / (t / predict U z)) *
          (1 - t / predict U z) ^ 2) := by ring
      _ ≤ vol U * (κ * boundaryShift U z) ^ 2 := mul_le_mul_of_nonneg_left hinner hV_pos.le
      _ ≤ 2 * vol U * (κ * boundaryShift U z) ^ 2 := by
          have hnn : 0 ≤ vol U * (κ * boundaryShift U z) ^ 2 :=
            mul_nonneg hV_pos.le (sq_nonneg _)
          linarith only [hnn]
  have hF0_bound := deficit_zero_le_div_ratio h81 h32 ht_pos htE
  have hF1_eq : deficit U 1 (predict U z) =
      Z ε U κ (predict U z) +
        (1 - ε / 8) * surfaceRatio 1 d * scaledPerim U κ / Real.sqrt (predict U z) := by
    unfold Z; ring
  have hA1_term_nn : 0 ≤
      (1 - ε / 8) * surfaceRatio 1 d * scaledPerim U κ / Real.sqrt (predict U z) := by
    have h1a : 0 ≤ 1 - ε / 8 := by linarith only [he.2]
    exact div_nonneg
      (mul_nonneg (mul_nonneg h1a (surfaceRatio_pos zero_le_one d).le)
        (scaledPerim_nonneg U hk0))
      (Real.sqrt_nonneg _)
  have hF1_pos : 0 < deficit U 1 (predict U z) := by linarith only [hs, hF1_eq, hA1_term_nn]
  have hterm_F0 : σ * (1 - t / predict U z) * (t / predict U z) ^ ((d : ℝ) / 2) *
      deficit U 0 t ≤ 32 * (κ * boundaryShift U z) * deficit U 1 (predict U z) := by
    have hcoeff_nn : 0 ≤ σ * (1 - t / predict U z) * (t / predict U z) ^ ((d : ℝ) / 2) :=
      mul_nonneg (mul_nonneg hσ.1 h1r_nn) (Real.rpow_nonneg hr0.le _)
    have hprod_le_q : σ * ((t / predict U z) ^ ((d : ℝ) / 2) / (t / predict U z)) *
        (1 - t / predict U z) ≤ κ * boundaryShift U z := by
      simpa only [one_mul] using mul_le_mul hsig_ratio_le1 h1r_le_q h1r_nn zero_le_one
    calc σ * (1 - t / predict U z) * (t / predict U z) ^ ((d : ℝ) / 2) * deficit U 0 t
        ≤ σ * (1 - t / predict U z) * (t / predict U z) ^ ((d : ℝ) / 2) *
          (32 * deficit U 1 (predict U z) / (t / predict U z)) :=
          mul_le_mul_of_nonneg_left hF0_bound hcoeff_nn
      _ = 32 * (σ * ((t / predict U z) ^ ((d : ℝ) / 2) / (t / predict U z)) *
          (1 - t / predict U z)) * deficit U 1 (predict U z) := by ring
      _ ≤ 32 * (κ * boundaryShift U z) * deficit U 1 (predict U z) := by
          have hm := mul_le_mul_of_nonneg_right hprod_le_q hF1_pos.le
          linarith only [hm]
  have hshift0 : surfaceRatio 0 d * scaledPerim U κ / Real.sqrt (predict U z) =
      κ * boundaryShift U z * vol U := shift_at_zero hU hz
  have hF1_le : deficit U 1 (predict U z) ≤
      Z ε U κ (predict U z) + (4 / 3 : ℝ) * vol U * (κ * boundaryShift U z) := by
    rw [hF1_eq]
    have hA10 := surfaceRatio_one_le_four_thirds_zero hd
    have hsp_div : 0 ≤ scaledPerim U κ / Real.sqrt (predict U z) :=
      div_nonneg (scaledPerim_nonneg U hk0) (Real.sqrt_nonneg _)
    have h1a_le1 : 1 - ε / 8 ≤ 1 := by linarith only [he.1]
    have hstep1 : (1 - ε / 8) * surfaceRatio 1 d * scaledPerim U κ / Real.sqrt (predict U z) ≤
        surfaceRatio 1 d * (scaledPerim U κ / Real.sqrt (predict U z)) := by
      rw [mul_div_assoc, mul_assoc]
      exact mul_le_of_le_one_left (mul_nonneg (surfaceRatio_pos zero_le_one d).le hsp_div) h1a_le1
    have hstep2 : surfaceRatio 1 d * (scaledPerim U κ / Real.sqrt (predict U z)) ≤
        (4 / 3 : ℝ) * (surfaceRatio 0 d * scaledPerim U κ / Real.sqrt (predict U z)) := by
      have hm := mul_le_mul_of_nonneg_right hA10 hsp_div
      have heq : (4 / 3 : ℝ) * surfaceRatio 0 d * (scaledPerim U κ / Real.sqrt (predict U z)) =
          (4 / 3 : ℝ) * (surfaceRatio 0 d * scaledPerim U κ / Real.sqrt (predict U z)) := by ring
      linarith only [hm, heq]
    rw [hshift0] at hstep2
    have heq2 : (4 / 3 : ℝ) * (κ * boundaryShift U z * vol U) =
        (4 / 3 : ℝ) * vol U * (κ * boundaryShift U z) := by ring
    linarith only [hstep1, hstep2, heq2]
  have hsub_total : vol U * (1 - (t / predict U z) ^ ((d : ℝ) / 2 + σ)) -
      σ * (1 - t / predict U z) * (t / predict U z) ^ ((d : ℝ) / 2) * (vol U - deficit U 0 t) ≤
      (1 - ε / 2) * vol U * (κ * boundaryShift U z) +
        46 * vol U * (κ * boundaryShift U z) ^ 2 +
        32 * (κ * boundaryShift U z) * Z ε U κ (predict U z) := by
    have halg : vol U * (1 - (t / predict U z) ^ ((d : ℝ) / 2 + σ)) -
        σ * (1 - t / predict U z) * (t / predict U z) ^ ((d : ℝ) / 2) * (vol U - deficit U 0 t) =
        vol U * (1 - (t / predict U z) ^ ((d : ℝ) / 2)) +
          vol U * (t / predict U z) ^ ((d : ℝ) / 2) *
            ((1 - (t / predict U z) ^ σ) - σ * (1 - t / predict U z)) +
          σ * (1 - t / predict U z) * (t / predict U z) ^ ((d : ℝ) / 2) * deficit U 0 t := by
      rw [Real.rpow_add hr0]; ring
    rw [halg]
    have hVu : vol U * (1 - (t / predict U z) ^ ((d : ℝ) / 2)) ≤
        (1 - ε / 2) * vol U * (κ * boundaryShift U z) := by
      have hm := mul_le_mul_of_nonneg_left hu_le hV_pos.le
      have heq : vol U * ((1 - ε / 2) * (κ * boundaryShift U z)) =
          (1 - ε / 2) * vol U * (κ * boundaryShift U z) := by ring
      linarith only [hm, heq]
    have h32F1 : 32 * (κ * boundaryShift U z) * deficit U 1 (predict U z) ≤
        32 * (κ * boundaryShift U z) * Z ε U κ (predict U z) +
          (128 / 3 : ℝ) * vol U * (κ * boundaryShift U z) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hF1_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) hq0)
      have heq : 32 * (κ * boundaryShift U z) *
          (Z ε U κ (predict U z) + (4 / 3 : ℝ) * vol U * (κ * boundaryShift U z)) =
          32 * (κ * boundaryShift U z) * Z ε U κ (predict U z) +
            (128 / 3 : ℝ) * vol U * (κ * boundaryShift U z) ^ 2 := by ring
      linarith only [hm, heq]
    have hvq2_nn : 0 ≤ vol U * (κ * boundaryShift U z) ^ 2 := mul_nonneg hV_pos.le (sq_nonneg _)
    linarith only [hVu, hterm_quad, hterm_F0, h32F1, hvq2_nn]
  have hVq_le_Asig : vol U * (κ * boundaryShift U z) ≤
      surfaceRatio σ d * scaledPerim U κ / Real.sqrt (predict U z) := by
    rw [mul_comm (vol U) _, ← hshift0]
    have hA0s := surfaceRatio_zero_le hd1 hσ.1
    have hsp_div : 0 ≤ scaledPerim U κ / Real.sqrt (predict U z) :=
      div_nonneg (scaledPerim_nonneg U hk0) (Real.sqrt_nonneg _)
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_right hA0s hsp_div
  have hS_nn : 0 ≤ surfaceRatio σ d * scaledPerim U κ / Real.sqrt (predict U z) :=
    div_nonneg (mul_nonneg (surfaceRatio_pos hσ.1 d).le (scaledPerim_nonneg U hk0))
      (Real.sqrt_nonneg _)
  have hat_S : (1 - ε / 8) * (surfaceRatio σ d * scaledPerim U κ / Real.sqrt (predict U z)) +
      Z ε U κ (predict U z) / 4 ≤ deficit U σ (predict U z) := by
    have h := ho σ hσ
    have heq : (1 - ε / 8) * surfaceRatio σ d * scaledPerim U κ / Real.sqrt (predict U z) =
        (1 - ε / 8) * (surfaceRatio σ d * scaledPerim U κ / Real.sqrt (predict U z)) := by ring
    linarith only [h, heq]
  have hrpow_F_ge :
      (ε / 4) * (surfaceRatio σ d * scaledPerim U κ / Real.sqrt (predict U z)) ≤
        (t / predict U z) ^ ((d : ℝ) / 2 + σ) * deficit U σ t :=
    persistence_absorb_algebra he.1 he.2 hq0 hq_eps hV_pos.le hs hS_nn hVq_le_Asig
      (by linarith only [hprop, hsub_total]) hat_S
  -- Convert `r^{ν + σ} F_σ(t) ≥ (ε / 4) A_σ (κ Σ) / √E` to `F_σ(t) ≥ (ε / 8) A_σ (κ Σ) / √t`.
  have hrpow_pos : 0 < (t / predict U z) ^ ((d : ℝ) / 2 + σ) := Real.rpow_pos_of_pos hr0 _
  have hlhs_nn : 0 ≤ (ε / 4) * (surfaceRatio σ d * scaledPerim U κ / Real.sqrt (predict U z)) :=
    mul_nonneg (by linarith only [he.1]) hS_nn
  have hFt_nn : 0 ≤ deficit U σ t :=
    nonneg_of_mul_nonneg_right (hlhs_nn.trans hrpow_F_ge) hrpow_pos
  have hrpow_le_sqrt : (t / predict U z) ^ ((d : ℝ) / 2 + σ) ≤ Real.sqrt (t / predict U z) := by
    rw [Real.sqrt_eq_rpow]
    have hexp : (d : ℝ) / 2 + σ = (1 / 2 : ℝ) + ((d : ℝ) / 2 + σ - 1 / 2) := by ring
    have hexp_nn : 0 ≤ (d : ℝ) / 2 + σ - 1 / 2 := by
      have h2d : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith only [h2d, hσ.1]
    rw [hexp, Real.rpow_add hr0]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hr0.le _) (Real.rpow_le_one hr0.le hr1 hexp_nn)
  have hsqrt_F_ge : (ε / 8) * surfaceRatio σ d * scaledPerim U κ / Real.sqrt (predict U z) ≤
      Real.sqrt (t / predict U z) * deficit U σ t := by
    have h1 : (ε / 8) * surfaceRatio σ d * scaledPerim U κ / Real.sqrt (predict U z) ≤
        (ε / 4) * (surfaceRatio σ d * scaledPerim U κ / Real.sqrt (predict U z)) := by
      have heq : (ε / 8) * surfaceRatio σ d * scaledPerim U κ / Real.sqrt (predict U z) =
          (ε / 8) * (surfaceRatio σ d * scaledPerim U κ / Real.sqrt (predict U z)) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right (by linarith only [he.1]) hS_nn
    have h2 : (t / predict U z) ^ ((d : ℝ) / 2 + σ) * deficit U σ t ≤
        Real.sqrt (t / predict U z) * deficit U σ t :=
      mul_le_mul_of_nonneg_right hrpow_le_sqrt hFt_nn
    linarith only [h1, hrpow_F_ge, h2]
  have hsqr : 0 < Real.sqrt (t / predict U z) := Real.sqrt_pos.mpr hr0
  have hsqE : 0 < Real.sqrt (predict U z) := Real.sqrt_pos.mpr hE
  have hsqt : Real.sqrt t = Real.sqrt (t / predict U z) * Real.sqrt (predict U z) := by
    have ht_eq : t = (t / predict U z) * predict U z := (div_mul_cancel₀ t hE.ne').symm
    conv_lhs => rw [ht_eq]
    exact Real.sqrt_mul hr0.le _
  rw [hsqt, div_le_iff₀ (mul_pos hsqr hsqE)]
  have hmul := (div_le_iff₀ hsqE).mp hsqrt_F_ge
  have heq_mul : deficit U σ t * (Real.sqrt (t / predict U z) * Real.sqrt (predict U z)) =
      Real.sqrt (t / predict U z) * deficit U σ t * Real.sqrt (predict U z) := by ring
  linarith only [hmul, heq_mul]

/-! ## 6. Discrete Weyl sum comparison via monotone Weyl summands -/

/-- Inverse of `predict U` on `[0, ∞)`: `predict U (L_{0,d} |U| x^{d/2}) = x`. -/
theorem predict_weyl_rpow (hd : 1 ≤ d) {U : Set (Euc d)} (hU : IsFiniteVolOpen U)
    {x : ℝ} (hx : 0 ≤ x) :
    predict U (weylConst 0 d * vol U * x ^ ((d : ℝ) / 2)) = x := by
  unfold predict
  have hL0 : 0 < weylConst 0 d := weylConst_pos le_rfl d
  have hV : 0 < vol U := hU.vol_pos
  have hLV : (weylConst 0 d * vol U) ≠ 0 := (mul_pos hL0 hV).ne'
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  rw [mul_div_cancel_left₀ _ hLV, ← Real.rpow_mul hx,
    show ((d : ℝ) / 2) * ((2 : ℝ) / d) = 1 by field_simp [hd0], Real.rpow_one]

/-- Characterization `predict U s ≤ t ↔ s ≤ L_{0,d} |U| t^{d/2}` for `0 ≤ s` and `0 ≤ t`. -/
theorem predict_le_iff_le_weyl (hd : 1 ≤ d) {U : Set (Euc d)} (hU : IsFiniteVolOpen U)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    predict U s ≤ t ↔ s ≤ weylConst 0 d * vol U * t ^ ((d : ℝ) / 2) := by
  have hLV : 0 < weylConst 0 d * vol U := mul_pos (weylConst_pos le_rfl d) hU.vol_pos
  constructor
  · intro hle
    have hr := Real.rpow_le_rpow (predict_nonneg hU hs) hle (by positivity : (0 : ℝ) ≤ (d : ℝ) / 2)
    rw [predict_rpow_nu hd hU hs, div_le_iff₀ hLV] at hr
    linarith only [hr, show t ^ ((d : ℝ) / 2) * (weylConst 0 d * vol U) =
      weylConst 0 d * vol U * t ^ ((d : ℝ) / 2) by ring]
  · intro hle
    calc predict U s
        ≤ predict U (weylConst 0 d * vol U * t ^ ((d : ℝ) / 2)) := predict_le hU hs hle
      _ = t := predict_weyl_rpow hd hU ht

private theorem sum_range_succ_head (h : ℕ → ℝ) (K : ℕ) :
    (∑ m ∈ Finset.range (K + 1), h m) = h 0 + ∑ k ∈ Finset.range K, h (k + 1) := by
  induction K with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun k => h (k + 1)), add_assoc]

private theorem integral_zero_to_nat_eq_sum {g : ℝ → ℝ} (M : ℕ)
    (hint : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable g volume a b) :
    (∫ s in (0 : ℝ)..(M : ℝ), g s) =
      ∑ m ∈ Finset.range M, ∫ s in (m : ℝ)..((m : ℝ) + 1), g s := by
  induction M with
  | zero => simp
  | succ n ih =>
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hn1 : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hint 0 (n : ℝ) le_rfl hn0) (hint (n : ℝ) ((n : ℝ) + 1) hn0 hn1)
    push_cast
    rw [← hadj, Finset.sum_range_succ, ih]

/-- Continuous-to-discrete Weyl comparison via monotonicity of the Weyl summand:
for every `0 ≤ σ` and `0 < t`,
`L_{σ,d} |U| t^{d/2 + σ} ≤ t^σ + ∑_{n ≥ 1} (t - P_n)_+^σ` (with closed count at `σ = 0`). -/
theorem weyl_continuous_le_add_discrete (hd : 1 ≤ d) {U : Set (Euc d)} (hU : IsFiniteVolOpen U)
    {t σ : ℝ} (ht : 0 < t) (hσ : 0 ≤ σ) :
    weylConst σ d * vol U * t ^ ((d : ℝ) / 2 + σ) ≤ t ^ σ + discrete U σ t := by
  let y : ℝ := weylConst 0 d * vol U * t ^ ((d : ℝ) / 2)
  have hL0 : 0 < weylConst 0 d := weylConst_pos le_rfl d
  have hV : 0 < vol U := hU.vol_pos
  have hy_pos : 0 < y := by
    dsimp [y]
    have := Real.rpow_pos_of_pos ht ((d : ℝ) / 2)
    positivity
  rcases hσ.eq_or_lt with rfl | hσpos
  · -- Case `σ = 0`: `discrete U 0 t = ⌊y⌋₊` and `y < ⌊y⌋₊ + 1`.
    rw [add_zero, Real.rpow_zero]
    change y ≤ 1 + discrete U 0 t
    unfold discrete
    rw [ite_eq_left rfl]
    have hset : {m : ℕ | 1 ≤ m ∧ predict U (m : ℝ) ≤ t} =
        ((Finset.Icc 1 ⌊y⌋₊ : Finset ℕ) : Set ℕ) := by
      ext m
      simp only [mem_ofPred_eq, Finset.coe_Icc, mem_Icc]
      rw [predict_le_iff_le_weyl hd hU (Nat.cast_nonneg m) ht.le]
      change (1 ≤ m ∧ (m : ℝ) ≤ y) ↔ (1 ≤ m ∧ m ≤ ⌊y⌋₊)
      rw [Nat.le_floor_iff hy_pos.le]
    rw [hset, Set.ncard_coe_finset, Nat.card_Icc, Nat.add_sub_cancel]
    linarith [Nat.lt_floor_add_one y]
  · -- Case `0 < σ`: evaluate `∫_0^y (t - P_s)_+^σ ds` via Beta substitution and bound by rectangle sum.
    let g : ℝ → ℝ := fun s => (max (t - predict U s) 0) ^ σ
    have hg_cont : ContinuousOn g (Ici 0) := by
      dsimp [g]
      unfold predict
      have hpred_cont : ContinuousOn (fun s : ℝ => (s / (weylConst 0 d * vol U)) ^ ((2 : ℝ) / d))
          (Ici 0) :=
        (continuousOn_id.div_const _).rpow_const fun _ _ => Or.inr (by positivity)
      exact (((continuous_id.max continuous_const).comp_continuousOn
        (continuousOn_const.sub hpred_cont)).rpow_const fun _ _ => Or.inr hσpos.le)
    have hg_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable g volume a b := by
      intro a b ha hab
      exact (hg_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha))).intervalIntegrable_of_Icc hab
    have hg_anti : ∀ a b : ℝ, 0 ≤ a → a ≤ b → g b ≤ g a := by
      intro a b ha hab
      dsimp [g]
      have hp := predict_le hU ha hab
      exact Real.rpow_le_rpow (le_max_right _ _)
        (max_le_max_right 0 (sub_le_sub_left hp t)) hσpos.le
    have hg_zero_of_ge : ∀ s : ℝ, y ≤ s → g s = 0 := by
      intro s hys
      dsimp [g]
      have hp : t ≤ predict U s := by
        rw [← predict_weyl_rpow hd hU ht.le]
        exact predict_le hU hy_pos.le hys
      rw [max_eq_right (sub_nonpos.mpr hp), Real.zero_rpow hσpos.ne']
    have hg0 : g 0 = t ^ σ := by
      dsimp [g]
      rw [predict_zero hd U, sub_zero, max_eq_left ht.le]
    -- Step A: `∫_0^y g = weylConst σ d * vol U * t^{d/2 + σ}`.
    have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by
      have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      positivity
    let f : ℝ → ℝ := fun u => weylConst 0 d * vol U * u ^ ((d : ℝ) / 2)
    let f' : ℝ → ℝ := fun u =>
      weylConst 0 d * vol U * (((d : ℝ) / 2) * u ^ ((d : ℝ) / 2 - 1))
    have hf_cont : ContinuousOn f (uIcc 0 t) := by
      dsimp [f]
      exact continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ => Or.inr hd_pos.le)
    have hff' : ∀ u ∈ Ioo (min 0 t) (max 0 t), HasDerivAt f (f' u) u := by
      intro u hu
      rw [min_eq_left ht.le, max_eq_right ht.le] at hu
      dsimp [f, f']
      exact (Real.hasDerivAt_rpow_const (p := (d : ℝ) / 2) (Or.inl hu.1.ne')).const_mul
        (weylConst 0 d * vol U)
    have hf'_nn : ∀ u ∈ Ioo (min 0 t) (max 0 t), 0 ≤ f' u := by
      intro u hu
      rw [min_eq_left ht.le, max_eq_right ht.le] at hu
      dsimp [f']
      have := Real.rpow_pos_of_pos hu.1 ((d : ℝ) / 2 - 1)
      positivity
    have hsubst := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (g := g) hf_cont hff' hf'_nn
    have hf0 : f 0 = 0 := by
      dsimp [f]
      rw [Real.zero_rpow hd_pos.ne', mul_zero]
    have hft : f t = y := rfl
    rw [hf0, hft] at hsubst
    have hcomp_eq : EqOn (fun u : ℝ => (g ∘ f) u * f' u)
        (fun u : ℝ => (weylConst 0 d * vol U * ((d : ℝ) / 2)) *
          (u ^ ((d : ℝ) / 2 - 1) * (t - u) ^ ((σ + 1) - 1))) (uIcc 0 t) := by
      intro u hu
      rw [uIcc_of_le ht.le] at hu
      dsimp [g, f, f']
      rw [predict_weyl_rpow hd hU hu.1, max_eq_left (sub_nonneg.mpr hu.2), add_sub_cancel_right]
      ring
    have hint_eval : (∫ s in (0 : ℝ)..y, g s) =
        weylConst σ d * vol U * t ^ ((d : ℝ) / 2 + σ) := by
      rw [← hsubst, intervalIntegral.integral_congr hcomp_eq,
        intervalIntegral.integral_const_mul,
        integral_beta_scaled hd_pos (by linarith : 0 < σ + 1) ht]
      have hexp : (d : ℝ) / 2 + (σ + 1) - 1 = (d : ℝ) / 2 + σ := by ring
      rw [hexp]
      unfold weylConst
      have h1 : (1 : ℝ) + 0 = 1 := by ring
      have h2 : (1 : ℝ) + σ = σ + 1 := by ring
      have h3 : (1 : ℝ) + (d : ℝ) / 2 = (d : ℝ) / 2 + 1 := by ring
      have h4 : σ + 1 + (d : ℝ) / 2 = (d : ℝ) / 2 + (σ + 1) := by ring
      have hGd : Real.Gamma ((d : ℝ) / 2 + 1) = ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) :=
        Real.Gamma_add_one hd_pos.ne'
      rw [h1, h2, h3, h4, Real.Gamma_one, hGd]
      have hG_d : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos hd_pos
      have hG_ds : 0 < Real.Gamma ((d : ℝ) / 2 + (σ + 1)) := Real.Gamma_pos_of_pos (by positivity)
      have hpi : 0 < (4 * Real.pi) ^ ((d : ℝ) / 2) := by positivity
      field_simp [hG_d.ne', hG_ds.ne', hpi.ne', hd_pos.ne']
    -- Step B: `∫_0^y g = ∫_0^{⌊y⌋₊ + 1} g ≤ g 0 + ∑_{k < ⌊y⌋₊} g (k + 1) = t^σ + discrete U σ t`.
    let K : ℕ := ⌊y⌋₊
    have hy_le_K1 : y ≤ ((K + 1 : ℕ) : ℝ) := by
      dsimp [K]; push_cast; exact (Nat.lt_floor_add_one y).le
    have htail0 : (∫ s in y..((K + 1 : ℕ) : ℝ), g s) = 0 := by
      have heq0 : EqOn g (fun _ => (0 : ℝ)) (uIcc y ((K + 1 : ℕ) : ℝ)) := by
        intro s hs
        rw [uIcc_of_le hy_le_K1] at hs
        exact hg_zero_of_ge s hs.1
      rw [intervalIntegral.integral_congr heq0, intervalIntegral.integral_zero]
    have hext : (∫ s in (0 : ℝ)..y, g s) = ∫ s in (0 : ℝ)..((K + 1 : ℕ) : ℝ), g s := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hg_int 0 y le_rfl hy_pos.le) (hg_int y ((K + 1 : ℕ) : ℝ) hy_pos.le hy_le_K1)
      rw [htail0, add_zero] at hadj
      exact hadj
    have hunit_le : ∀ m : ℕ, (∫ s in (m : ℝ)..((m : ℝ) + 1), g s) ≤ g (m : ℝ) := by
      intro m
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hm1 : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
      have hmono := intervalIntegral.integral_mono_on hm1
        (hg_int (m : ℝ) ((m : ℝ) + 1) hm0 hm1)
        (intervalIntegrable_const (μ := volume) (a := (m : ℝ)) (b := (m : ℝ) + 1) (c := g (m : ℝ)))
        (fun s hs => hg_anti (m : ℝ) s hm0 hs.1)
      simpa using hmono
    have hsum_le : (∫ s in (0 : ℝ)..((K + 1 : ℕ) : ℝ), g s) ≤
        g 0 + ∑ k ∈ Finset.range K, g ((k : ℝ) + 1) := by
      rw [integral_zero_to_nat_eq_sum (K + 1) hg_int]
      refine (Finset.sum_le_sum fun m _ => hunit_le m).trans ?_
      rw [sum_range_succ_head (fun m : ℕ => g (m : ℝ)) K]
      push_cast
      exact le_rfl
    have hdisc_eq : discrete U σ t = ∑ k ∈ Finset.range K, g ((k : ℝ) + 1) := by
      unfold discrete
      rw [ite_eq_right hσpos.ne']
      refine tsum_eq_sum fun k hk => ?_
      rw [Finset.mem_range, not_lt] at hk
      have hk_ge : y ≤ (k : ℝ) + 1 := by
        have hK_le : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        dsimp [K] at hK_le
        linarith [Nat.lt_floor_add_one y]
      exact hg_zero_of_ge ((k : ℝ) + 1) hk_ge
    rw [← hint_eval, hext, ← hg0, hdisc_eq]
    exact hsum_le

/-- Strict comparison `riesz U σ t < discrete U σ t` whenever `0 ≤ σ`, `0 < t`, and the
unnormalized deficit strictly exceeds `t ^ σ`. -/
theorem riesz_lt_discrete_of_unnormalized_deficit (hd : 1 ≤ d) {U : Set (Euc d)}
    (hU : IsFiniteVolOpen U) {t σ : ℝ} (ht : 0 < t) (hσ : 0 ≤ σ)
    (hdef : t ^ σ < weylConst σ d * t ^ ((d : ℝ) / 2 + σ) * deficit U σ t) :
    riesz U σ t < discrete U σ t := by
  have hws : 0 < weylConst σ d * t ^ ((d : ℝ) / 2 + σ) :=
    mul_pos (weylConst_pos hσ d) (Real.rpow_pos_of_pos ht _)
  have hunnorm : weylConst σ d * t ^ ((d : ℝ) / 2 + σ) * deficit U σ t =
      weylConst σ d * vol U * t ^ ((d : ℝ) / 2 + σ) - riesz U σ t := by
    unfold deficit
    rw [mul_sub, mul_div_cancel₀ _ hws.ne']
    ring
  rw [hunnorm] at hdef
  have hw := weyl_continuous_le_add_discrete hd hU ht hσ
  linarith only [hdef, hw]

/-! ## 7. Proof of `DrumShape.Persistence d` -/

/-- Main persistence theorem of Section 13 (lines 1467--1527), proving `DrumShape.Persistence d`
from area scaling, ball perimeter positivity, and the three cited `Means` estimates on each
finite-volume open set `U` (`Means` Theorems 8.1, 3.2, and 7.1). -/
theorem persistence_of_means (hd : 2 ≤ d) (hA : AreaScaling d) (hp : 0 < ballArea d)
    (h81 : ∀ U : Set (Euc d), IsFiniteVolOpen U → MeansCountLossBound U)
    (h32 : ∀ U : Set (Euc d), IsFiniteVolOpen U → MeansOrderOneLossBound U)
    (h71 : ∀ U : Set (Euc d), IsFiniteVolOpen U → MeansHighOrderDiscreteBound U) :
    Persistence d := by
  have hd1 : 1 ≤ d := by omega
  intro ε he
  have hx0_pos : 0 < x0 ε := (x0_bounds he.1 he.2).1
  let δ : ℝ := x0 ε / 2
  have hδ : 0 < δ := half_pos hx0_pos
  have hL1 : 0 < weylConst 1 d := weylConst_pos zero_le_one d
  have hL0 : 0 < weylConst 0 d := weylConst_pos le_rfl d
  have hsc : 0 < shiftConstant d := shiftConstant_pos hp
  let c0 : ℝ := (ε / 8) * (weylConst 1 d / weylConst 0 d) * shiftConstant d
  have hc0 : 0 < c0 := by dsimp [c0]; have := he.1; positivity
  have hgrow : Tendsto (fun N : ℝ => rankPower d (δ * N)) atTop atTop :=
    (rankPower_grows hd).comp (tendsto_id.const_mul_atTop hδ)
  filter_upwards [hgrow.eventually (eventually_gt_atTop (1 / c0)),
    eventually_gt_atTop (1 / δ)] with N hN_rp hN_δ U hU κ hk x hx hq hs ho j hj
  have h1_lt_δN : 1 < δ * N := by
    rw [mul_comm]
    exact (div_lt_iff₀ hδ).mp hN_δ
  have hN_pos : 0 < N := pos_of_mul_pos_right (zero_lt_one.trans h1_lt_δN) hδ.le
  have hz : 0 < N * x := mul_pos hN_pos (hx0_pos.trans hx.1)
  have hq_small : (1 - ε / 2) * (κ * boundaryShift U (N * x)) ≤ 1 / 2 := by
    have h1e : 1 - ε / 2 ≤ 1 := by linarith only [he.1]
    calc (1 - ε / 2) * (κ * boundaryShift U (N * x))
        ≤ 1 * (ε / 1024) := mul_le_mul h1e hq.2 hq.1 zero_le_one
      _ ≤ 1 / 2 := by linarith only [he.2]
  have hδN_le_j : δ * N ≤ (j : ℝ) := by
    have h1 : x0 ε * N ≤ N * x := by
      rw [mul_comm N]
      exact mul_le_mul_of_nonneg_right hx.1.le hN_pos.le
    have h2 : (N * x) / 2 ≤ lowerRank ε (N * x) (κ * boundaryShift U (N * x)) := by
      unfold lowerRank
      have hhalf : (1 / 2 : ℝ) ≤ 1 - (1 - ε / 2) * (κ * boundaryShift U (N * x)) := by
        linarith only [hq_small]
      have hm := mul_le_mul_of_nonneg_left hhalf hz.le
      linarith only [hm]
    have h3 : δ * N ≤ (N * x) / 2 := by dsimp [δ]; linarith only [h1]
    exact (h3.trans h2).trans hj.1
  have h1_lt_j : (1 : ℝ) < (j : ℝ) := h1_lt_δN.trans_le hδN_le_j
  intro t ht
  have hdef_seg : ∀ σ ∈ Icc (0 : ℝ) 1,
      (ε / 8) * surfaceRatio σ d * scaledPerim U κ / Real.sqrt t ≤ deficit U σ t :=
    fun σ hσ => deficit_ge_on_segment hd hA hp hU (h81 U hU) (h32 U hU) he hk hz hq hs ho hj ht hσ
  refine ⟨?_, hdef_seg⟩
  intro σ hσ0
  by_cases hσ1 : σ ≤ 1
  · -- Orders `0 ≤ σ ≤ 1`: show `t^σ < L_{σ,d} t^{d/2 + σ} F_σ(t)` and apply Weyl summand rounding.
    have ht_pos : 0 < t := (predict_pos hU (zero_lt_one.trans h1_lt_j)).trans_le ht.1
    let y : ℝ := weylConst 0 d * vol U * t ^ ((d : ℝ) / 2)
    have hj_le_y : (j : ℝ) ≤ y :=
      (predict_le_iff_le_weyl hd1 hU (zero_le_one.trans h1_lt_j.le) ht_pos.le).mp ht.1
    have hδN_le_y : δ * N ≤ y := hδN_le_j.trans hj_le_y
    have hy_pos : 0 < y := (zero_lt_one.trans h1_lt_δN).trans_le hδN_le_y
    have hpred_y : predict U y = t := predict_weyl_rpow hd1 hU ht_pos.le
    have hFt_ge := hdef_seg σ ⟨hσ0, hσ1⟩
    have hA0s : surfaceRatio 0 d ≤ surfaceRatio σ d := surfaceRatio_zero_le hd1 hσ0
    have hL1s : weylConst 1 d ≤ weylConst σ d := weylConst_anti hσ0 hσ1 d
    have hshift_y : surfaceRatio 0 d * scaledPerim U κ / Real.sqrt t =
        κ * boundaryShift U y * vol U := by
      rw [← hpred_y]
      exact shift_at_zero hU hy_pos
    have hFt_ge0 : (ε / 8) * (κ * boundaryShift U y * vol U) ≤ deficit U σ t := by
      rw [← hshift_y]
      refine le_trans ?_ hFt_ge
      have hsp_div : 0 ≤ scaledPerim U κ / Real.sqrt t :=
        div_nonneg (scaledPerim_nonneg U (zero_le_one.trans hk.1)) (Real.sqrt_nonneg t)
      have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA0s hsp_div)
        (by linarith only [he.1] : (0 : ℝ) ≤ ε / 8)
      linarith only [hm, show (ε / 8) * (surfaceRatio 0 d * (scaledPerim U κ / Real.sqrt t)) =
        (ε / 8) * (surfaceRatio 0 d * scaledPerim U κ / Real.sqrt t) by ring,
        show (ε / 8) * (surfaceRatio σ d * (scaledPerim U κ / Real.sqrt t)) =
        (ε / 8) * surfaceRatio σ d * scaledPerim U κ / Real.sqrt t by ring]
    have hts_pos : 0 < t ^ σ := Real.rpow_pos_of_pos ht_pos σ
    have htp_eq : t ^ ((d : ℝ) / 2 + σ) = (y / (weylConst 0 d * vol U)) * t ^ σ := by
      rw [Real.rpow_add ht_pos]
      dsimp [y]
      have hV : 0 < vol U := hU.vol_pos
      field_simp [hL0.ne', hV.ne']
    have hrp_mono : rankPower d (δ * N) ≤ rankPower d y := by
      unfold rankPower
      have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
      have hexp : 0 ≤ 1 - 1 / (d : ℝ) :=
        sub_nonneg.mpr ((div_le_one (by linarith only [hd_gt1])).mpr hd_gt1.le)
      exact Real.rpow_le_rpow (zero_lt_one.trans h1_lt_δN).le hδN_le_y hexp
    have hc0_gt1 : 1 < c0 * rankPower d (δ * N) := (div_lt_iff₀' hc0).mp hN_rp
    have hcoeff_gt1 : 1 < (ε / 8) * (weylConst 1 d / weylConst 0 d) * κ * (y * boundaryShift U y) := by
      rw [shift_mul hA hU hy_pos]
      have h1 : c0 * rankPower d (δ * N) ≤ c0 * rankPower d y :=
        mul_le_mul_of_nonneg_left hrp_mono hc0.le
      have h2 : c0 * rankPower d y ≤
          (ε / 8) * (weylConst 1 d / weylConst 0 d) * κ * (shiftConstant d * rankPower d y) := by
        have hpos_rhs : 0 ≤ (ε / 8) * (weylConst 1 d / weylConst 0 d) *
            (shiftConstant d * rankPower d y) := by
          unfold rankPower
          have := he.1
          positivity
        have hm := mul_le_mul_of_nonneg_right hk.1 hpos_rhs
        dsimp [c0]
        linarith only [hm, show 1 * ((ε / 8) * (weylConst 1 d / weylConst 0 d) *
            (shiftConstant d * rankPower d y)) =
            (ε / 8) * (weylConst 1 d / weylConst 0 d) * shiftConstant d * rankPower d y by ring,
          show κ * ((ε / 8) * (weylConst 1 d / weylConst 0 d) *
            (shiftConstant d * rankPower d y)) =
            (ε / 8) * (weylConst 1 d / weylConst 0 d) * κ * (shiftConstant d * rankPower d y) by ring]
      exact hc0_gt1.trans_le (h1.trans h2)
    have hunnorm_gt : t ^ σ < weylConst σ d * t ^ ((d : ℝ) / 2 + σ) * deficit U σ t := by
      have hby_pos : 0 < boundaryShift U y := by
        rw [shift_formula hA hU hy_pos]
        positivity
      have hV_pos : 0 < vol U := hU.vol_pos
      have hlhs_nn : 0 ≤ (ε / 8) * (κ * boundaryShift U y * vol U) := by
        have := he.1; have := hk.1; positivity
      have htp_pos : 0 < t ^ ((d : ℝ) / 2 + σ) := Real.rpow_pos_of_pos ht_pos _
      have hprod1 : weylConst 1 d * t ^ ((d : ℝ) / 2 + σ) *
          ((ε / 8) * (κ * boundaryShift U y * vol U)) ≤
          weylConst σ d * t ^ ((d : ℝ) / 2 + σ) * deficit U σ t := by
        have hws_le : weylConst 1 d * t ^ ((d : ℝ) / 2 + σ) ≤
            weylConst σ d * t ^ ((d : ℝ) / 2 + σ) :=
          mul_le_mul_of_nonneg_right hL1s htp_pos.le
        exact mul_le_mul hws_le hFt_ge0 hlhs_nn
          (mul_nonneg (weylConst_pos hσ0 d).le htp_pos.le)
      have hrewrite : weylConst 1 d * t ^ ((d : ℝ) / 2 + σ) *
          ((ε / 8) * (κ * boundaryShift U y * vol U)) =
          ((ε / 8) * (weylConst 1 d / weylConst 0 d) * κ * (y * boundaryShift U y)) * t ^ σ := by
        rw [htp_eq]
        field_simp [hL0.ne', hV_pos.ne']
      rw [hrewrite] at hprod1
      have hstrict : 1 * t ^ σ <
          ((ε / 8) * (weylConst 1 d / weylConst 0 d) * κ * (y * boundaryShift U y)) * t ^ σ :=
        mul_lt_mul_of_pos_right hcoeff_gt1 hts_pos
      rw [one_mul] at hstrict
      exact hstrict.trans_le hprod1
    exact riesz_lt_discrete_of_unnormalized_deficit hd1 hU ht_pos hσ0 hunnorm_gt
  · -- High orders `1 < σ`: apply `Means` Theorem 7.1 (`MeansHighOrderDiscreteBound`).
    have hσ_gt1 : 1 < σ := not_le.mp hσ1
    have hpred1_lt : predict U 1 < t := by
      have hlt : predict U (1 * 1) < predict U (1 * (j : ℝ)) :=
        strictMonoOn_predict_mul hd1 hU zero_lt_one (mem_Ioi.mpr zero_lt_one)
          (mem_Ioi.mpr (zero_lt_one.trans h1_lt_j)) h1_lt_j
      simp only [one_mul] at hlt
      exact hlt.trans_le ht.1
    exact h71 U hU t hpred1_lt σ hσ_gt1

/-- `RecordBounds d` from `Drum/Defs/Core.lean` already supplies `MeansCountLossBound U` at every
positive energy `E > 0`. -/
theorem meansCountLossBound_of_recordBounds (hd : 1 ≤ d) (hm : RecordBounds d)
    {U : Set (Euc d)} (hU : IsFiniteVolOpen U) :
    MeansCountLossBound U := by
  intro E hE
  have hε : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rcases x0_bounds hε.1 hε.2 with ⟨hx0_pos, hx0_lt1, _⟩
  let x1 : ℝ := (x0 (1 / 4) + 1) / 2
  have hx1_mem : x1 ∈ Ioo (x0 (1 / 4)) 1 := ⟨by dsimp [x1]; linarith, by dsimp [x1]; linarith⟩
  have hx1_pos : 0 < x1 := hx0_pos.trans hx1_mem.1
  let y : ℝ := weylConst 0 d * vol U * E ^ ((d : ℝ) / 2)
  have hy_pos : 0 < y := by
    dsimp [y]
    have := weylConst_pos le_rfl d
    have := hU.vol_pos
    have := Real.rpow_pos_of_pos hE ((d : ℝ) / 2)
    positivity
  let N1 : ℝ := y / x1
  have hN1_pos : 0 < N1 := div_pos hy_pos hx1_pos
  have h81 := (hm (1 / 4) hε N1 hN1_pos U hU).2.1 x1 hx1_mem
  have hNx : N1 * x1 = y := div_mul_cancel₀ y hx1_pos.ne'
  rw [hNx, predict_weyl_rpow hd hU hE.le] at h81
  exact h81

/-- `RecordBounds d` from `Drum/Defs/Core.lean` already supplies `MeansOrderOneLossBound U` at every
positive energy `E > 0`. -/
theorem meansOrderOneLossBound_of_recordBounds (hd : 1 ≤ d) (hm : RecordBounds d)
    {U : Set (Euc d)} (hU : IsFiniteVolOpen U) :
    MeansOrderOneLossBound U := by
  intro E hE
  have hε : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  let y : ℝ := weylConst 0 d * vol U * E ^ ((d : ℝ) / 2)
  have hy_pos : 0 < y := by
    dsimp [y]
    have := weylConst_pos le_rfl d
    have := hU.vol_pos
    have := Real.rpow_pos_of_pos hE ((d : ℝ) / 2)
    positivity
  have h32 := (hm (1 / 4) hε y hy_pos U hU).2.2
  unfold MeansLossBound at h32
  rwa [predict_weyl_rpow hd hU hE.le] at h32

/-- Convenience specialization of `persistence_of_means` using `RecordBounds d` from
`Drum/Defs/Core.lean` together with `MeansHighOrderDiscreteBound` (`Means` Theorem 7.1). -/
theorem persistence_of_recordBounds (hd : 2 ≤ d) (hA : AreaScaling d) (hp : 0 < ballArea d)
    (hm : RecordBounds d)
    (h71 : ∀ U : Set (Euc d), IsFiniteVolOpen U → MeansHighOrderDiscreteBound U) :
    Persistence d :=
  persistence_of_means hd hA hp
    (fun _ hU => meansCountLossBound_of_recordBounds (by omega) hm hU)
    (fun _ hU => meansOrderOneLossBound_of_recordBounds (by omega) hm hU)
    h71

end DrumShape
