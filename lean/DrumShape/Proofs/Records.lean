-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import Drum.Proofs.Variational

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
namespace DrumShape

namespace Records

open scoped ENNReal NNReal

variable {d : ℕ}

/-! ## 1. Local definitions and hypotheses for Section 13 -/

/-- Scaled ball perimeter `κ Σ = κ P(B_V)`, allowing a multiplier `κ ∈ [1, 2]`. -/
def scaledPerim (U : Set (Euc d)) (κ : ℝ) : ℝ :=
  κ * (perimeter (equalVolBall U)).toReal

/-- Ball second-term model `G(t) = (L_0 A_0 (κ Σ) / ρ) t^ρ` with `ρ = d/2 + 1/2`. -/
def G (U : Set (Euc d)) (κ t : ℝ) : ℝ :=
  (weylConst 0 d * surfaceRatio 0 d * scaledPerim U κ / ((d : ℝ) / 2 + 1 / 2)) *
    t ^ ((d : ℝ) / 2 + 1 / 2)

/-- Normalized difference `f(x) = (H(E) - (1 - a) G(E)) / √x` for `0 < x` (`E = P_{Nx}`),
with `f(0) = 0` and `a = ε / 8`. -/
def recordFun (ε N : ℝ) (U : Set (Euc d)) (κ x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else (H U (predict U (N * x)) - (1 - ε / 8) * G U κ (predict U (N * x))) / Real.sqrt x

/-- Running maximum `m(x) = max_{0 ≤ y ≤ x} f(y)`. -/
def runningMax (ε N : ℝ) (U : Set (Euc d)) (κ x : ℝ) : ℝ :=
  sSup (recordFun ε N U κ '' Icc 0 x)

/-- Record energy parameter set `ℛ ⊆ (x_0, 1)` where `E = P_{Nx}` is off the spectrum,
both derivatives `f'(x)` and `m'(x)` exist, and `m'(x) > 0`. -/
def recordSet (ε N : ℝ) (U : Set (Euc d)) (κ : ℝ) : Set ℝ :=
  {x ∈ Ioo (x0 ε) 1 | Regular U (predict U (N * x)) ∧
    DifferentiableAt ℝ (recordFun ε N U κ) x ∧
    DifferentiableAt ℝ (runningMax ε N U κ) x ∧
    0 < deriv (runningMax ε N U κ) x}

/-- Order-one surplus `Z = F_1(E) - (1 - a) A_1 (κ Σ) / √E` at energy `E`. -/
def Z (ε : ℝ) (U : Set (Euc d)) (κ E : ℝ) : ℝ :=
  deficit U 1 E - (1 - ε / 8) * surfaceRatio 1 d * scaledPerim U κ / Real.sqrt E

/-- Record majorant `J_*(t) = (1 - a) G(t) + (t / E)^{ν/2} (H(E) - (1 - a) G(E))`. -/
def JStar (ε : ℝ) (U : Set (Euc d)) (κ E t : ℝ) : ℝ :=
  (1 - ε / 8) * G U κ t +
    (t / E) ^ ((d : ℝ) / 4) * (H U E - (1 - ε / 8) * G U κ E)

/-- Hypothesis (13.3): `∫_0^T H(t) dt ≥ (1 - a/2) ∫_0^T G(t) dt` with `T = P_N` and `a = ε / 8`. -/
def AveragingBound (ε N : ℝ) (U : Set (Euc d)) (κ : ℝ) : Prop :=
  (1 - (ε / 8) / 2) * (∫ t in (0 : ℝ)..predict U N, G U κ t) ≤
    ∫ t in (0 : ℝ)..predict U N, H U t

/-- Estimate (13.5) at energy `E`: `F_σ(E) ≥ (1 - a) A_σ (κ Σ) / √E + Z / 4` for `0 ≤ σ ≤ 1`. -/
def AllOrdersAt (ε : ℝ) (U : Set (Euc d)) (κ E : ℝ) : Prop :=
  ∀ σ ∈ Icc (0 : ℝ) 1,
    (1 - ε / 8) * surfaceRatio σ d * scaledPerim U κ / Real.sqrt E +
      Z ε U κ E / 4 ≤ deficit U σ E

/-! ## 2. Gamma, Beta integral, and Weyl constant identities -/

lemma surfaceRatio_pos {σ : ℝ} (hσ : 0 ≤ σ) (d : ℕ) : 0 < surfaceRatio σ d := by
  unfold surfaceRatio
  have h1 := weylConst_pos hσ (d - 1)
  have h2 := weylConst_pos hσ d
  positivity

lemma scaledPerim_nonneg (U : Set (Euc d)) {κ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ scaledPerim U κ :=
  mul_nonneg hκ ENNReal.toReal_nonneg

lemma weylConst_zero_eq_mul_one (d : ℕ) :
    weylConst 0 d = ((d : ℝ) / 2 + 1) * weylConst 1 d := by
  unfold weylConst
  have hpos : (0 : ℝ) < 1 + (d : ℝ) / 2 := by positivity
  have hG : Real.Gamma (2 + (d : ℝ) / 2) =
      (1 + (d : ℝ) / 2) * Real.Gamma (1 + (d : ℝ) / 2) := by
    have heq : (2 : ℝ) + (d : ℝ) / 2 = (1 + (d : ℝ) / 2) + 1 := by ring
    rw [heq, Real.Gamma_add_one hpos.ne']
  have h1 : (1 : ℝ) + 0 = 1 := by ring
  have h2 : (1 : ℝ) + 1 = 2 := by ring
  rw [h1, h2, Real.Gamma_one, Real.Gamma_two, hG]
  have hGpos : 0 < Real.Gamma (1 + (d : ℝ) / 2) := Real.Gamma_pos_of_pos hpos
  have hpipos : 0 < (4 * Real.pi) ^ ((d : ℝ) / 2) := by positivity
  field_simp
  ring

lemma G_eq_weylConst_one (hd : 1 ≤ d) (U : Set (Euc d)) (κ t : ℝ) :
    G U κ t = weylConst 1 d * surfaceRatio 1 d * scaledPerim U κ *
      t ^ ((d : ℝ) / 2 + 1 / 2) := by
  unfold G surfaceRatio
  have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simp [Nat.cast_sub hd]
  have h0 : weylConst 0 d ≠ 0 := (weylConst_pos le_rfl d).ne'
  have h1 : weylConst 1 d ≠ 0 := (weylConst_pos zero_le_one d).ne'
  have hrel := weylConst_zero_eq_mul_one (d - 1)
  rw [hd1] at hrel
  have hrho : ((d : ℝ) - 1) / 2 + 1 = (d : ℝ) / 2 + 1 / 2 := by ring
  rw [hrho] at hrel
  have hrhopos : (0 : ℝ) < (d : ℝ) / 2 + 1 / 2 := by positivity
  field_simp [h0, h1, hrhopos.ne']
  rw [hrel]
  ring

lemma G_nonneg (U : Set (Euc d)) {κ t : ℝ} (hκ : 0 ≤ κ) (ht : 0 ≤ t) : 0 ≤ G U κ t := by
  unfold G
  have h1 := weylConst_pos le_rfl d
  have h2 := surfaceRatio_pos le_rfl d
  have h3 := scaledPerim_nonneg U hκ
  have h4 : 0 ≤ t ^ ((d : ℝ) / 2 + 1 / 2) := Real.rpow_nonneg ht _
  positivity

lemma H_sub_G_eq_Z (hd : 1 ≤ d) (ε : ℝ) (U : Set (Euc d)) (κ : ℝ) {E : ℝ} (hE : 0 < E) :
    H U E - (1 - ε / 8) * G U κ E =
      weylConst 1 d * E ^ ((d : ℝ) / 2 + 1) * Z ε U κ E := by
  rw [G_eq_weylConst_one hd]
  unfold H Z
  have hsqrt : Real.sqrt E = E ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow E
  have hpow : E ^ ((d : ℝ) / 2 + 1) / Real.sqrt E = E ^ ((d : ℝ) / 2 + 1 / 2) := by
    rw [hsqrt, ← Real.rpow_sub hE]
    congr 1; ring
  have hsqpos : 0 < Real.sqrt E := Real.sqrt_pos.mpr hE
  rw [mul_sub]
  congr 1
  calc (1 - ε / 8) * (weylConst 1 d * surfaceRatio 1 d * scaledPerim U κ *
          E ^ ((d : ℝ) / 2 + 1 / 2))
      = weylConst 1 d * ((1 - ε / 8) * surfaceRatio 1 d * scaledPerim U κ) *
          (E ^ ((d : ℝ) / 2 + 1) / Real.sqrt E) := by rw [hpow]; ring
    _ = weylConst 1 d * E ^ ((d : ℝ) / 2 + 1) *
          ((1 - ε / 8) * surfaceRatio 1 d * scaledPerim U κ / Real.sqrt E) := by ring

/-- Log-convexity inequality for the Gamma ratio appearing in Section 13:
for `ν ≥ 1` and `0 < σ ≤ 1`,
`1 / 4 ≤ ν / (2 (ν + 1)) ≤ Γ(1 + ν/2) Γ(ν + 1 + σ) / (Γ(ν/2 + σ) Γ(ν + 2))`. -/
lemma gamma_ratio_ge_quarter {ν σ : ℝ} (hν : 1 ≤ ν) (hσ0 : 0 < σ) :
    1 / 4 ≤ ν / (2 * (ν + 1)) ∧
      ν / (2 * (ν + 1)) ≤
        (Real.Gamma (1 + ν / 2) * Real.Gamma (ν + 1 + σ)) /
          (Real.Gamma (ν / 2 + σ) * Real.Gamma (ν + 2)) := by
  have h14 : 1 / 4 ≤ ν / (2 * (ν + 1)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  refine ⟨h14, ?_⟩
  let u : ℝ := ν / 2
  let v : ℝ := ν + 1
  have hu : 0 < u := by dsimp [u]; positivity
  have hvu : 0 < v - u := by dsimp [u, v]; linarith
  have hvσ : 0 < v + σ := by dsimp [v]; positivity
  let Δ : ℝ := (v - u) + σ
  have hΔ : 0 < Δ := add_pos hvu hσ0
  let p : ℝ := (v - u) / Δ
  let q : ℝ := σ / Δ
  have hp : 0 < p := div_pos hvu hΔ
  have hq : 0 < q := div_pos hσ0 hΔ
  have hpq : p + q = 1 := by dsimp [p, q, Δ]; rw [← add_div, div_self hΔ.ne']
  have hcomb1 : p * u + q * (v + σ) = u + σ := by
    dsimp [p, q, Δ]
    field_simp [hΔ.ne']
    ring
  have hcomb2 : q * u + p * (v + σ) = v := by
    dsimp [p, q, Δ]
    field_simp [hΔ.ne']
    ring
  have hc1 := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hu hvσ hp hq hpq
  rw [hcomb1] at hc1
  have hc2 := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hu hvσ hq hp (by linarith)
  rw [hcomb2] at hc2
  have hGu : 0 < Real.Gamma u := Real.Gamma_pos_of_pos hu
  have hGv : 0 < Real.Gamma v := Real.Gamma_pos_of_pos (by dsimp [v]; positivity)
  have hGuσ : 0 < Real.Gamma (u + σ) := Real.Gamma_pos_of_pos (add_pos hu hσ0)
  have hGvσ : 0 < Real.Gamma (v + σ) := Real.Gamma_pos_of_pos hvσ
  have hprod : Real.Gamma (u + σ) * Real.Gamma v ≤ Real.Gamma u * Real.Gamma (v + σ) := by
    calc Real.Gamma (u + σ) * Real.Gamma v
        ≤ (Real.Gamma u ^ p * Real.Gamma (v + σ) ^ q) *
            (Real.Gamma u ^ q * Real.Gamma (v + σ) ^ p) :=
          mul_le_mul hc1 hc2 hGv.le (by positivity)
      _ = (Real.Gamma u ^ p * Real.Gamma u ^ q) *
            (Real.Gamma (v + σ) ^ q * Real.Gamma (v + σ) ^ p) := by ring
      _ = Real.Gamma u ^ (p + q) * Real.Gamma (v + σ) ^ (q + p) := by
          rw [← Real.rpow_add hGu, ← Real.rpow_add hGvσ]
      _ = Real.Gamma u * Real.Gamma (v + σ) := by
          rw [hpq, show q + p = (1 : ℝ) by linarith, Real.rpow_one, Real.rpow_one]
  have hG1 : Real.Gamma (1 + ν / 2) = (ν / 2) * Real.Gamma u := by
    dsimp [u]
    rw [add_comm (1 : ℝ) (ν / 2), Real.Gamma_add_one hu.ne']
  have hG2 : Real.Gamma (ν + 2) = (ν + 1) * Real.Gamma v := by
    dsimp [v]
    rw [show ν + 2 = (ν + 1) + 1 by ring, Real.Gamma_add_one (by positivity)]
  rw [hG1, hG2]
  change ν / (2 * (ν + 1)) ≤
    ((ν / 2) * Real.Gamma u * Real.Gamma (v + σ)) / (Real.Gamma (u + σ) * ((ν + 1) * Real.Gamma v))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hprod (show 0 ≤ ν * (ν + 1) by positivity)
  linarith

/-- Real scaled Beta integralability on `0..E` for `0 < u`, `0 < v`, `0 < E`. -/
lemma intervalIntegrable_beta_scaled {u v E : ℝ} (hu : 0 < u) (hv : 0 < v) (hE : 0 < E) :
    IntervalIntegrable (fun t : ℝ => t ^ (u - 1) * (E - t) ^ (v - 1)) volume 0 E := by
  have hleft : IntervalIntegrable (fun t : ℝ => t ^ (u - 1) * (E - t) ^ (v - 1))
      volume 0 (E / 2) := by
    apply IntervalIntegrable.mul_continuousOn
    · exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    · refine continuousOn_of_forall_continuousAt fun t ht => ?_
      rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ E / 2)] at ht
      exact (continuousAt_const.sub continuousAt_id).rpow_const
        (Or.inl (by change E - t ≠ 0; linarith [ht.2]))
  have hright : IntervalIntegrable (fun t : ℝ => t ^ (u - 1) * (E - t) ^ (v - 1))
      volume (E / 2) E := by
    rw [show (fun t : ℝ => t ^ (u - 1) * (E - t) ^ (v - 1)) =
      (fun t : ℝ => (E - t) ^ (v - 1) * t ^ (u - 1)) by ext t; ring]
    apply IntervalIntegrable.mul_continuousOn
    · have hr := @intervalIntegral.intervalIntegrable_rpow' 0 (E / 2) (v - 1) (by linarith)
      have hcomp := hr.comp_sub_left E
      have hsub1 : E - E / 2 = E / 2 := by ring
      have hsub2 : E - 0 = E := by ring
      rw [hsub1, hsub2] at hcomp
      exact hcomp.symm
    · refine continuousOn_of_forall_continuousAt fun t ht => ?_
      rw [uIcc_of_le (by linarith : E / 2 ≤ E)] at ht
      exact continuousAt_id.rpow_const (Or.inl (by change t ≠ 0; linarith [ht.1]))
  exact hleft.trans hright

/-- Real scaled Beta integral evaluation:
`∫_0^E t^{u - 1} (E - t)^{v - 1} dt = E^{u + v - 1} Γ(u) Γ(v) / Γ(u + v)`. -/
lemma integral_beta_scaled {u v E : ℝ} (hu : 0 < u) (hv : 0 < v) (hE : 0 < E) :
    (∫ t in (0 : ℝ)..E, t ^ (u - 1) * (E - t) ^ (v - 1)) =
      E ^ (u + v - 1) * (Real.Gamma u * Real.Gamma v / Real.Gamma (u + v)) := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hcongr : (∫ t in (0 : ℝ)..E, (((t ^ (u - 1) * (E - t) ^ (v - 1) : ℝ)) : ℂ)) =
      ∫ t in (0 : ℝ)..E, (t : ℂ) ^ ((u : ℂ) - 1) * ((E : ℂ) - (t : ℂ)) ^ ((v : ℂ) - 1) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hE.le] at ht
    rw [Complex.ofReal_mul, Complex.ofReal_cpow ht.1 (u - 1),
      Complex.ofReal_cpow (sub_nonneg.mpr ht.2) (v - 1)]
    push_cast
    rfl
  rw [hcongr, Complex.betaIntegral_scaled (u : ℂ) (v : ℂ) hE,
    Complex.betaIntegral_eq_Gamma_mul_div (u : ℂ) (v : ℂ) (by simpa) (by simpa)]
  rw [show (u : ℂ) + (v : ℂ) = ((u + v : ℝ) : ℂ) by push_cast; rfl,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  push_cast
  rw [Complex.ofReal_cpow hE.le (u + v - 1)]
  push_cast
  rfl

/-! ## 3. Prediction scaling, finite Riesz sums, and calculus of `H` -/

lemma nonEmpty_of_isFiniteVolOpen {U : Set (Euc d)} (hU : IsFiniteVolOpen U) : U ≠ ∅ := by
  intro hemp
  have hpos := hU.2.1
  rw [hemp, measure_empty] at hpos
  exact lt_irrefl _ hpos

lemma predict_pos {U : Set (Euc d)} (hU : IsFiniteVolOpen U) {y : ℝ} (hy : 0 < y) :
    0 < predict U y := by
  unfold predict
  have h1 := weylConst_pos le_rfl d
  have h2 := hU.vol_pos
  have hbase : 0 < y / (weylConst 0 d * vol U) := by positivity
  exact Real.rpow_pos_of_pos hbase _

lemma predict_nonneg {U : Set (Euc d)} (hU : IsFiniteVolOpen U) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ predict U y := by
  unfold predict
  have h1 := weylConst_pos le_rfl d
  have h2 := hU.vol_pos
  exact Real.rpow_nonneg (by positivity) _

lemma predict_zero (hd : 1 ≤ d) (U : Set (Euc d)) : predict U 0 = 0 := by
  unfold predict
  rw [zero_div, Real.zero_rpow]
  have : (0 : ℝ) < d := by exact_mod_cast hd
  positivity

lemma predict_mul {U : Set (Euc d)} (hU : IsFiniteVolOpen U) {N x : ℝ}
    (hN : 0 ≤ N) (hx : 0 ≤ x) :
    predict U (N * x) = predict U N * x ^ ((2 : ℝ) / d) := by
  unfold predict
  have h1 := weylConst_pos le_rfl d
  have h2 := hU.vol_pos
  rw [mul_div_right_comm, Real.mul_rpow (by positivity) hx]

lemma predict_rpow_nu (hd : 1 ≤ d) {U : Set (Euc d)} (hU : IsFiniteVolOpen U)
    {y : ℝ} (hy : 0 ≤ y) :
    (predict U y) ^ ((d : ℝ) / 2) = y / (weylConst 0 d * vol U) := by
  unfold predict
  have h1 := weylConst_pos le_rfl d
  have h2 := hU.vol_pos
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  rw [← Real.rpow_mul (by positivity), show (2 : ℝ) / d * ((d : ℝ) / 2) = 1 by field_simp,
    Real.rpow_one]

lemma predict_mul_rpow_nu (hd : 1 ≤ d) {U : Set (Euc d)} (hU : IsFiniteVolOpen U)
    {N x : ℝ} (hN : 0 ≤ N) (hx : 0 ≤ x) :
    (predict U (N * x)) ^ ((d : ℝ) / 2) = (predict U N) ^ ((d : ℝ) / 2) * x := by
  rw [predict_rpow_nu hd hU (mul_nonneg hN hx), predict_rpow_nu hd hU hN]
  ring

lemma hasDerivAt_predict_mul (hd : 1 ≤ d) {U : Set (Euc d)} (hU : IsFiniteVolOpen U)
    {N x : ℝ} (hN : 0 < N) (hx : 0 < x) :
    HasDerivAt (fun z : ℝ => predict U (N * z))
      (predict U (N * x) / (((d : ℝ) / 2) * x)) x := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hfun : EqOn (fun z : ℝ => predict U (N * z))
      (fun z : ℝ => predict U N * z ^ ((2 : ℝ) / d)) (Ioi 0) := fun z hz =>
    predict_mul hU hN.le (mem_Ioi.mp hz).le
  have hd1 : HasDerivAt (fun z : ℝ => predict U N * z ^ ((2 : ℝ) / d))
      (predict U N * (((2 : ℝ) / d) * x ^ ((2 : ℝ) / d - 1))) x :=
    (Real.hasDerivAt_rpow_const (p := (2 : ℝ) / d) (Or.inl hx.ne')).const_mul (predict U N)
  have hd2 : HasDerivAt (fun z : ℝ => predict U (N * z))
      (predict U N * (((2 : ℝ) / d) * x ^ ((2 : ℝ) / d - 1))) x :=
    hd1.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) hfun)
  convert hd2 using 1
  rw [predict_mul hU hN.le hx.le, Real.rpow_sub hx, Real.rpow_one]
  field_simp [hx.ne', hd0.ne']

lemma strictMonoOn_predict_mul (hd : 1 ≤ d) {U : Set (Euc d)} (hU : IsFiniteVolOpen U)
    {N : ℝ} (hN : 0 < N) :
    StrictMonoOn (fun x : ℝ => predict U (N * x)) (Ioi 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [predict_mul hU hN.le (mem_Ioi.mp hx).le, predict_mul hU hN.le (mem_Ioi.mp hy).le]
  have hT : 0 < predict U N := predict_pos hU hN
  have hdpos : 0 < (2 : ℝ) / d := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (mem_Ioi.mp hx).le hxy hdpos) hT

lemma volume_not_regular_eq_zero (U : Set (Euc d)) :
    volume {E : ℝ | ¬ Regular U E} = 0 := by
  have hsub : {E : ℝ | ¬ Regular U E} ⊆ ⋃ k : ℕ, ({dirichletEig0 U k} : Set ℝ) := by
    intro E hE
    unfold Regular at hE
    push Not at hE
    rcases hE with ⟨k, hk⟩
    exact mem_iUnion.mpr ⟨k, hk.symm⟩
  have hcnt : (⋃ k : ℕ, ({dirichletEig0 U k} : Set ℝ)).Countable :=
    countable_iUnion fun k => countable_singleton _
  exact (hcnt.mono hsub).measure_zero volume

lemma volume_not_regular_predict_eq_zero (hd : 1 ≤ d) {U : Set (Euc d)} (hU : IsFiniteVolOpen U)
    {N : ℝ} (hN : 0 < N) :
    volume {x ∈ Ioi (0 : ℝ) | ¬ Regular U (predict U (N * x))} = 0 := by
  have hinj := (strictMonoOn_predict_mul hd hU hN).injOn
  have hsub : {x ∈ Ioi (0 : ℝ) | ¬ Regular U (predict U (N * x))} ⊆
      ⋃ k : ℕ, {x ∈ Ioi (0 : ℝ) | predict U (N * x) = dirichletEig0 U k} := by
    rintro x ⟨hx, hnr⟩
    unfold Regular at hnr
    push Not at hnr
    rcases hnr with ⟨k, hk⟩
    exact mem_iUnion.mpr ⟨k, hx, hk.symm⟩
  have hcnt : (⋃ k : ℕ, {x ∈ Ioi (0 : ℝ) | predict U (N * x) = dirichletEig0 U k}).Countable := by
    refine countable_iUnion fun k => Set.Subsingleton.countable ?_
    rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩
    exact hinj hx1 hy1 (hx2.trans hy2.symm)
  exact (hcnt.mono hsub).measure_zero volume

lemma exists_eig_gt (hd : 1 ≤ d) {U : Set (Euc d)} (hU : IsFiniteVolOpen U) (B : ℝ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → B < dirichletEig0 U k := by
  have ht := dirichletEig0_tendsto_atTop hd hU
  rcases (tendsto_atTop.mp ht (B + 1)).exists_forall_of_atTop with ⟨K, hK⟩
  exact ⟨K, fun k hk => by linarith [hK k hk]⟩

lemma rieszMean_eq_sum_of_le {U : Set (Euc d)} (hUne : U ≠ ∅) {σ B : ℝ} (hσ : 0 < σ)
    {K : ℕ} (hK : ∀ k : ℕ, K ≤ k → B < dirichletEig0 U k) {t : ℝ} (ht : t ≤ B) :
    rieszMean σ U t = ∑ k ∈ Finset.range K, (max (t - dirichletEig0 U k) 0) ^ σ := by
  unfold rieszMean
  rw [ite_eq_right_iff.mpr fun h => (hUne h).elim]
  refine tsum_eq_sum fun k hk => ?_
  rw [Finset.mem_range, not_lt] at hk
  have hlt : t < dirichletEig0 U k := ht.trans_lt (hK k hk)
  rw [max_eq_right (by linarith), Real.zero_rpow hσ.ne']

lemma dirichletCount_eq_sum_of_le {U : Set (Euc d)} (hUne : U ≠ ∅) {B : ℝ}
    {K : ℕ} (hK : ∀ k : ℕ, K ≤ k → B < dirichletEig0 U k) {t : ℝ} (ht : t ≤ B) :
    (dirichletCount U t : ℝ) =
      ∑ k ∈ Finset.range K, if dirichletEig0 U k ≤ t then (1 : ℝ) else 0 := by
  unfold dirichletCount
  rw [ite_eq_right_iff.mpr fun h => (hUne h).elim]
  have hset : {k : ℕ | dirichletEig0 U k ≤ t} =
      (((Finset.range K).filter fun k => dirichletEig0 U k ≤ t) : Set ℕ) := by
    ext k
    simp only [Finset.coe_filter, Finset.mem_range, mem_ofPred_eq]
    refine ⟨fun hle => ⟨?_, hle⟩, fun h => h.2⟩
    by_contra hge
    have hgt := hK k (not_lt.mp hge)
    linarith
  rw [hset, Set.ncard_coe_finset, Finset.card_filter]
  push_cast
  rfl

lemma H_eq_sub (U : Set (Euc d)) {t : ℝ} (ht : 0 ≤ t) :
    H U t = weylConst 1 d * vol U * t ^ ((d : ℝ) / 2 + 1) - riesz U 1 t := by
  rcases ht.eq_or_lt with rfl | hpos
  · unfold H riesz rieszMean
    have hp : ((d : ℝ) / 2 + 1) ≠ 0 := by positivity
    rw [Real.zero_rpow hp, mul_zero, zero_mul, mul_zero, zero_sub,
      ite_eq_right_iff.mpr fun h => by norm_num at h]
    by_cases hU : U = ∅
    · simp [hU]
    · have hfun : ∀ k : ℕ, max (-dirichletEig0 U k) 0 = 0 := fun k =>
        max_eq_right (by linarith [dirichletEig0_nonneg U k])
      simp [hU, hfun]
  · unfold H deficit
    have hw : 0 < weylConst 1 d * t ^ ((d : ℝ) / 2 + 1) := by
      have := weylConst_pos zero_le_one d
      positivity
    rw [mul_sub, mul_div_cancel₀ _ hw.ne']
    ring

lemma exists_lipschitzOnWith_of_abs_sub {f : ℝ → ℝ} {s : Set ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ L * |x - y|) :
    ∃ C : ℝ≥0, LipschitzOnWith C f s := by
  refine ⟨Real.toNNReal L, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => ?_⟩
  simpa only [Real.dist_eq, Real.coe_toNNReal L hL] using hf x hx y hy

lemma exists_lipschitzOnWith_rpow {p T : ℝ} (hp : 1 ≤ p) (hT : 0 ≤ T) :
    ∃ C : ℝ≥0, LipschitzOnWith C (fun t : ℝ => t ^ p) (Icc 0 T) := by
  let L : ℝ := p * T ^ (p - 1)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hp0 : p ≠ 0 := by linarith
  have hbound : ∀ x ∈ Icc (0 : ℝ) T, ∀ y ∈ Icc (0 : ℝ) T, x ≤ y → |y ^ p - x ^ p| ≤ L * (y - x) := by
    intro x hx y hy hxy
    rcases hx.1.eq_or_lt with rfl | hxpos
    · rw [Real.zero_rpow hp0, sub_zero, sub_zero, abs_of_nonneg (Real.rpow_nonneg hy.1 _)]
      rcases hy.1.eq_or_lt with rfl | hypos
      · simp [Real.zero_rpow hp0]
      · have hyp : y ^ p = y ^ (p - 1) * y := by
          rw [← Real.rpow_add_one hypos.ne', sub_add_cancel]
        have hyle : y ^ (p - 1) ≤ T ^ (p - 1) :=
          Real.rpow_le_rpow hy.1 hy.2 (by linarith)
        have h1 : y ^ (p - 1) ≤ p * T ^ (p - 1) :=
          hyle.trans (le_mul_of_one_le_left (Real.rpow_nonneg hT _) hp)
        rw [hyp]
        exact mul_le_mul_of_nonneg_right h1 hy.1
    · rcases hxy.eq_or_lt with rfl | hlt
      · simp
      · have hmvt := (convex_Icc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun t : ℝ => t ^ p) (C := L)
          (fun t (ht : t ∈ Icc x y) => (Real.hasDerivAt_rpow_const (p := p)
            (Or.inl (hxpos.trans_le ht.1).ne')).hasDerivWithinAt)
          (fun t (ht : t ∈ Icc x y) => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith)
              (Real.rpow_nonneg (hxpos.le.trans ht.1) _))]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (hxpos.le.trans ht.1) (ht.2.trans hy.2) (by linarith))
              (by linarith))
          (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy)
        simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] using hmvt
  refine exists_lipschitzOnWith_of_abs_sub hL fun x hx y hy => ?_
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (x ^ p), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hbound x hx y hy hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hbound y hy x hx hyx

lemma exists_lipschitzOnWith_H (hd : 1 ≤ d) {U : Set (Euc d)} (hU : IsFiniteVolOpen U)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ C : ℝ≥0, LipschitzOnWith C (H U) (Icc 0 T) := by
  have hUne := nonEmpty_of_isFiniteVolOpen hU
  rcases exists_eig_gt hd hU (T + 1) with ⟨K, hK⟩
  have hp1 : (1 : ℝ) ≤ (d : ℝ) / 2 + 1 := by
    have : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    linarith
  rcases exists_lipschitzOnWith_rpow (p := (d : ℝ) / 2 + 1) (T := T) hp1 hT with ⟨Cr, hCr⟩
  have hCr' := lipschitzOnWith_iff_dist_le_mul.mp hCr
  let cW : ℝ := weylConst 1 d * vol U
  have hcW : 0 ≤ cW := mul_nonneg (weylConst_pos zero_le_one d).le hU.vol_pos.le
  have hCr_nn : 0 ≤ (Cr : ℝ) := Cr.2
  refine exists_lipschitzOnWith_of_abs_sub (L := cW * (Cr : ℝ) + (K : ℝ)) (by positivity) ?_
  intro x hx y hy
  rw [H_eq_sub U hx.1, H_eq_sub U hy.1]
  unfold riesz
  simp only [one_ne_zero, ↓reduceIte]
  rw [rieszMean_eq_sum_of_le hUne zero_lt_one hK (by linarith [hx.2]),
    rieszMean_eq_sum_of_le hUne zero_lt_one hK (by linarith [hy.2])]
  have h1 : |weylConst 1 d * vol U * x ^ ((d : ℝ) / 2 + 1) -
      weylConst 1 d * vol U * y ^ ((d : ℝ) / 2 + 1)| ≤
      cW * (Cr : ℝ) * |x - y| := by
    have hdxy := hCr' x hx y hy
    simp only [Real.dist_eq] at hdxy
    have hmul := mul_le_mul_of_nonneg_left hdxy hcW
    have habs : |weylConst 1 d * vol U * x ^ ((d : ℝ) / 2 + 1) -
        weylConst 1 d * vol U * y ^ ((d : ℝ) / 2 + 1)| =
        cW * |x ^ ((d : ℝ) / 2 + 1) - y ^ ((d : ℝ) / 2 + 1)| := by
      dsimp only [cW]
      rw [← mul_sub, abs_mul, abs_of_nonneg hcW]
    rw [habs]
    linarith
  have h2 : |(∑ k ∈ Finset.range K, (max (x - dirichletEig0 U k) 0) ^ (1 : ℝ)) -
      (∑ k ∈ Finset.range K, (max (y - dirichletEig0 U k) 0) ^ (1 : ℝ))| ≤
      (K : ℝ) * |x - y| := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.range K,
          |(max (x - dirichletEig0 U k) 0) ^ (1 : ℝ) -
            (max (y - dirichletEig0 U k) 0) ^ (1 : ℝ)|
        ≤ ∑ _k ∈ Finset.range K, |x - y| := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [Real.rpow_one, Real.rpow_one]
          have hm := abs_max_sub_max_le_abs (x - dirichletEig0 U k) (y - dirichletEig0 U k) 0
          simpa using hm
      _ = (K : ℝ) * |x - y| := by simp
  calc |(cW * x ^ ((d : ℝ) / 2 + 1) -
          ∑ k ∈ Finset.range K, (max (x - dirichletEig0 U k) 0) ^ (1 : ℝ)) -
        (cW * y ^ ((d : ℝ) / 2 + 1) -
          ∑ k ∈ Finset.range K, (max (y - dirichletEig0 U k) 0) ^ (1 : ℝ))|
      = |(cW * x ^ ((d : ℝ) / 2 + 1) - cW * y ^ ((d : ℝ) / 2 + 1)) -
          ((∑ k ∈ Finset.range K, (max (x - dirichletEig0 U k) 0) ^ (1 : ℝ)) -
            (∑ k ∈ Finset.range K, (max (y - dirichletEig0 U k) 0) ^ (1 : ℝ)))| := by ring_nf
    _ ≤ |cW * x ^ ((d : ℝ) / 2 + 1) - cW * y ^ ((d : ℝ) / 2 + 1)| +
          |(∑ k ∈ Finset.range K, (max (x - dirichletEig0 U k) 0) ^ (1 : ℝ)) -
            (∑ k ∈ Finset.range K, (max (y - dirichletEig0 U k) 0) ^ (1 : ℝ))| := abs_sub _ _
    _ ≤ (cW * (Cr : ℝ) + (K : ℝ)) * |x - y| := by linarith

lemma continuousOn_H (hd : 1 ≤ d) {U : Set (Euc d)} (hU : IsFiniteVolOpen U)
    {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (H U) (Icc 0 T) := by
  rcases exists_lipschitzOnWith_H hd hU hT with ⟨C, hC⟩
  exact hC.continuousOn

lemma absolutelyContinuousOnInterval_H (hd : 1 ≤ d) {U : Set (Euc d)} (hU : IsFiniteVolOpen U)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (H U) a b := by
  rcases exists_lipschitzOnWith_H hd hU (ha.trans hab) with ⟨C, hC⟩
  exact (hC.mono (by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha le_rfl)).absolutelyContinuousOnInterval

lemma hasDerivAt_max_sub_zero {lam E : ℝ} (hne : lam ≠ E) :
    HasDerivAt (fun t : ℝ => max (t - lam) 0) (if lam ≤ E then (1 : ℝ) else 0) E := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp only [hlt.le, ↓reduceIte]
    have hev : (fun t : ℝ => max (t - lam) 0) =ᶠ[𝓝 E] (fun t : ℝ => t - lam) := by
      filter_upwards [isOpen_Ioi.mem_nhds hlt] with t ht
      exact max_eq_left (sub_nonneg.mpr (mem_Ioi.mp ht).le)
    exact ((hasDerivAt_id E).sub_const lam).congr_of_eventuallyEq hev
  · simp only [not_le.mpr hgt, ↓reduceIte]
    have hev : (fun t : ℝ => max (t - lam) 0) =ᶠ[𝓝 E] (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [isOpen_Iio.mem_nhds hgt] with t ht
      exact max_eq_right (sub_nonpos.mpr (mem_Iio.mp ht).le)
    exact (hasDerivAt_const E (0 : ℝ)).congr_of_eventuallyEq hev

lemma hasDerivAt_H (hd : 1 ≤ d) {U : Set (Euc d)} (hU : IsFiniteVolOpen U)
    {E : ℝ} (hE : 0 < E) (hreg : Regular U E) :
    HasDerivAt (H U) (weylConst 0 d * E ^ ((d : ℝ) / 2) * deficit U 0 E) E := by
  have hUne := nonEmpty_of_isFiniteVolOpen hU
  rcases exists_eig_gt hd hU (E + 1) with ⟨K, hK⟩
  have hev : H U =ᶠ[𝓝 E] fun t : ℝ =>
      weylConst 1 d * vol U * t ^ ((d : ℝ) / 2 + 1) -
        ∑ k ∈ Finset.range K, max (t - dirichletEig0 U k) 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds (⟨hE, by linarith⟩ : E ∈ Ioo 0 (E + 1))] with t ht
    rw [H_eq_sub U ht.1.le]
    unfold riesz
    simp only [one_ne_zero, ↓reduceIte]
    rw [rieszMean_eq_sum_of_le hUne zero_lt_one hK ht.2.le]
    simp [Real.rpow_one]
  have hd1 : HasDerivAt (fun t : ℝ => weylConst 1 d * vol U * t ^ ((d : ℝ) / 2 + 1))
      ((weylConst 1 d * vol U) * (((d : ℝ) / 2 + 1) * E ^ ((d : ℝ) / 2))) E := by
    have hr := Real.hasDerivAt_rpow_const (x := E) (p := (d : ℝ) / 2 + 1) (Or.inl hE.ne')
    rw [add_sub_cancel_right] at hr
    exact hr.const_mul (weylConst 1 d * vol U)
  have hd2 : HasDerivAt (fun t : ℝ => ∑ k ∈ Finset.range K, max (t - dirichletEig0 U k) 0)
      (∑ k ∈ Finset.range K, if dirichletEig0 U k ≤ E then (1 : ℝ) else 0) E := by
    have hsum := HasDerivAt.sum (u := Finset.range K)
      (fun k (_ : k ∈ Finset.range K) => hasDerivAt_max_sub_zero (E := E) (hreg k))
    convert hsum using 1
    ext t; simp
  have hdsub := (hd1.sub hd2).congr_of_eventuallyEq hev
  convert hdsub using 1
  rw [← dirichletCount_eq_sum_of_le hUne hK (by linarith : E ≤ E + 1)]
  unfold deficit riesz
  simp only [↓reduceIte, add_zero]
  have hw0 : 0 < weylConst 0 d * E ^ ((d : ℝ) / 2) := by
    have := weylConst_pos le_rfl d
    positivity
  rw [mul_sub, mul_div_cancel₀ _ hw0.ne', weylConst_zero_eq_mul_one d]
  ring

lemma step_rpow_integrable_and_integral {lam E σ : ℝ} (hlam : 0 ≤ lam) (hE : 0 < E) (hσ : 0 < σ) :
    IntervalIntegrable (fun t : ℝ => (if lam ≤ t then (1 : ℝ) else 0) * (E - t) ^ (σ - 1))
      volume 0 E ∧
    σ * (∫ t in (0 : ℝ)..E, (if lam ≤ t then (1 : ℝ) else 0) * (E - t) ^ (σ - 1)) =
      (max (E - lam) 0) ^ σ := by
  by_cases hle : E ≤ lam
  · have heq : EqOn (fun t : ℝ => (if lam ≤ t then (1 : ℝ) else 0) * (E - t) ^ (σ - 1))
        (fun _ => (0 : ℝ)) (uIoo 0 E) := by
      intro t ht
      rw [uIoo_of_le hE.le] at ht
      simp [not_le.mpr (ht.2.trans_le hle)]
    have hint : IntervalIntegrable
        (fun t : ℝ => (if lam ≤ t then (1 : ℝ) else 0) * (E - t) ^ (σ - 1)) volume 0 E :=
      (intervalIntegrable_const (μ := volume) (a := 0) (b := E) (c := (0 : ℝ))).congr_uIoo heq.symm
    refine ⟨hint, ?_⟩
    rw [intervalIntegral.integral_congr_uIoo heq, intervalIntegral.integral_zero, mul_zero,
      max_eq_right (sub_nonpos.mpr hle), Real.zero_rpow hσ.ne']
  · push Not at hle
    have heq1 : EqOn (fun t : ℝ => (if lam ≤ t then (1 : ℝ) else 0) * (E - t) ^ (σ - 1))
        (fun _ => (0 : ℝ)) (uIoo 0 lam) := by
      intro t ht
      rw [uIoo_of_le hlam] at ht
      simp [not_le.mpr ht.2]
    have hint1 : IntervalIntegrable
        (fun t : ℝ => (if lam ≤ t then (1 : ℝ) else 0) * (E - t) ^ (σ - 1)) volume 0 lam :=
      (intervalIntegrable_const (μ := volume) (a := 0) (b := lam) (c := (0 : ℝ))).congr_uIoo heq1.symm
    have heq2 : EqOn (fun t : ℝ => (if lam ≤ t then (1 : ℝ) else 0) * (E - t) ^ (σ - 1))
        (fun t : ℝ => (E - t) ^ (σ - 1)) (uIoo lam E) := by
      intro t ht
      rw [uIoo_of_le hle.le] at ht
      simp [ht.1.le]
    have hrpow2 : IntervalIntegrable (fun t : ℝ => (E - t) ^ (σ - 1)) volume lam E := by
      have hr := @intervalIntegral.intervalIntegrable_rpow' 0 (E - lam) (σ - 1) (by linarith)
      have hcomp := hr.comp_sub_left E
      rw [sub_sub_cancel, sub_zero] at hcomp
      exact hcomp.symm
    have hint2 : IntervalIntegrable
        (fun t : ℝ => (if lam ≤ t then (1 : ℝ) else 0) * (E - t) ^ (σ - 1)) volume lam E :=
      hrpow2.congr_uIoo heq2.symm
    refine ⟨hint1.trans hint2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
      intervalIntegral.integral_congr_uIoo heq1, intervalIntegral.integral_zero, zero_add,
      intervalIntegral.integral_congr_uIoo heq2,
      intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (σ - 1)) E,
      sub_self, integral_rpow (Or.inl (by linarith)), sub_add_cancel,
      Real.zero_rpow hσ.ne', sub_zero, mul_div_cancel₀ _ hσ.ne',
      max_eq_left (sub_nonneg.mpr hle.le)]

lemma deficit_mul_eq_integral_deriv_H (hd : 1 ≤ d) {U : Set (Euc d)} (hU : IsFiniteVolOpen U)
    {σ E : ℝ} (hσ0 : 0 < σ) (hE : 0 < E) :
    IntervalIntegrable (fun t : ℝ => deriv (H U) t * (E - t) ^ (σ - 1)) volume 0 E ∧
    weylConst σ d * E ^ ((d : ℝ) / 2 + σ) * deficit U σ E =
      σ * ∫ t in (0 : ℝ)..E, deriv (H U) t * (E - t) ^ (σ - 1) := by
  have hUne := nonEmpty_of_isFiniteVolOpen hU
  rcases exists_eig_gt hd hU (E + 1) with ⟨K, hK⟩
  have hlead_int : IntervalIntegrable
      (fun t : ℝ => weylConst 0 d * vol U * t ^ ((d : ℝ) / 2) * (E - t) ^ (σ - 1)) volume 0 E := by
    have hb := intervalIntegrable_beta_scaled (u := (d : ℝ) / 2 + 1) (v := σ)
      (by positivity) hσ0 hE
    rw [add_sub_cancel_right] at hb
    simpa only [mul_assoc] using hb.const_mul (weylConst 0 d * vol U)
  have hlead_val : σ * (∫ t in (0 : ℝ)..E,
      weylConst 0 d * vol U * t ^ ((d : ℝ) / 2) * (E - t) ^ (σ - 1)) =
      weylConst σ d * vol U * E ^ ((d : ℝ) / 2 + σ) := by
    have heq : (fun t : ℝ => weylConst 0 d * vol U * t ^ ((d : ℝ) / 2) * (E - t) ^ (σ - 1)) =
        fun t : ℝ => (weylConst 0 d * vol U) *
          (t ^ (((d : ℝ) / 2 + 1) - 1) * (E - t) ^ (σ - 1)) := by
      ext t; rw [add_sub_cancel_right]; ring
    rw [heq, intervalIntegral.integral_const_mul,
      integral_beta_scaled (by positivity) hσ0 hE]
    have hexp : (d : ℝ) / 2 + 1 + σ - 1 = (d : ℝ) / 2 + σ := by ring
    rw [hexp]
    unfold weylConst
    have h1 : (1 : ℝ) + 0 = 1 := by ring
    have h2 : (1 : ℝ) + (d : ℝ) / 2 = (d : ℝ) / 2 + 1 := by ring
    have h3 : (1 : ℝ) + σ + (d : ℝ) / 2 = (d : ℝ) / 2 + 1 + σ := by ring
    have hGs : Real.Gamma (1 + σ) = σ * Real.Gamma σ := by
      rw [add_comm, Real.Gamma_add_one hσ0.ne']
    rw [h1, h2, h3, Real.Gamma_one, hGs]
    have hG1 : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hG2 : 0 < Real.Gamma ((d : ℝ) / 2 + 1 + σ) := Real.Gamma_pos_of_pos (by positivity)
    have hpi : 0 < (4 * Real.pi) ^ ((d : ℝ) / 2) := by positivity
    field_simp
  have hsum_int : IntervalIntegrable
      (fun t : ℝ => (∑ k ∈ Finset.range K,
        (if dirichletEig0 U k ≤ t then (1 : ℝ) else 0) * (E - t) ^ (σ - 1))) volume 0 E := by
    have hs := IntervalIntegrable.sum (Finset.range K) fun k _ =>
      (step_rpow_integrable_and_integral (dirichletEig0_nonneg U k) hE hσ0).1
    convert hs using 1
    ext t; simp
  have hsum_val : σ * (∫ t in (0 : ℝ)..E, ∑ k ∈ Finset.range K,
      (if dirichletEig0 U k ≤ t then (1 : ℝ) else 0) * (E - t) ^ (σ - 1)) =
      riesz U σ E := by
    rw [intervalIntegral.integral_finsetSum fun k _ =>
      (step_rpow_integrable_and_integral (dirichletEig0_nonneg U k) hE hσ0).1,
      Finset.mul_sum]
    unfold riesz
    simp only [hσ0.ne', ↓reduceIte]
    rw [rieszMean_eq_sum_of_le hUne hσ0 hK (by linarith : E ≤ E + 1)]
    exact Finset.sum_congr rfl fun k _ =>
      (step_rpow_integrable_and_integral (dirichletEig0_nonneg U k) hE hσ0).2
  have hae : ∀ᵐ t : ℝ ∂volume, t ∈ uIoc 0 E →
      deriv (H U) t * (E - t) ^ (σ - 1) =
        weylConst 0 d * vol U * t ^ ((d : ℝ) / 2) * (E - t) ^ (σ - 1) -
          ∑ k ∈ Finset.range K,
            (if dirichletEig0 U k ≤ t then (1 : ℝ) else 0) * (E - t) ^ (σ - 1) := by
    have hreg_ae : ∀ᵐ t : ℝ ∂volume, Regular U t := by
      rw [ae_iff]; exact volume_not_regular_eq_zero U
    filter_upwards [hreg_ae] with t hreg ht
    rw [uIoc_of_le hE.le] at ht
    have ht0 : 0 < t := ht.1
    rw [(hasDerivAt_H hd hU ht0 hreg).deriv]
    unfold deficit riesz
    simp only [↓reduceIte, add_zero]
    have hw0 : 0 < weylConst 0 d * t ^ ((d : ℝ) / 2) := by
      have := weylConst_pos le_rfl d
      positivity
    rw [mul_sub, mul_div_cancel₀ _ hw0.ne',
      dirichletCount_eq_sum_of_le hUne hK (by linarith [ht.2] : t ≤ E + 1),
      ← Finset.sum_mul]
    ring
  have hint : IntervalIntegrable (fun t : ℝ => deriv (H U) t * (E - t) ^ (σ - 1)) volume 0 E := by
    refine (hlead_int.sub hsum_int).congr_ae ?_
    change ∀ᵐ t ∂volume.restrict (uIoc 0 E), _
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae] with t ht hmem using (ht hmem).symm
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_sub hlead_int hsum_int, mul_sub, hlead_val, hsum_val]
  unfold deficit
  have hws : 0 < weylConst σ d * E ^ ((d : ℝ) / 2 + σ) := by
    have := weylConst_pos hσ0.le d
    positivity
  rw [mul_sub, mul_div_cancel₀ _ hws.ne']
  ring

/-! ## 4. Record energies: continuity, Lipschitzness, running maximum, and (13.4) -/

lemma x0_bounds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    0 < x0 ε ∧ x0 ε < 1 ∧ Real.sqrt (x0 ε) = (ε / 8) / 112 := by
  unfold x0
  have ha : 0 < (ε / 8) / 112 := by linarith
  have ha1 : (ε / 8) / 112 < 1 := by linarith
  refine ⟨sq_pos_of_pos ha, ?_, Real.sqrt_sq ha.le⟩
  nlinarith

lemma recordFun_pos_eq {ε N : ℝ} {U : Set (Euc d)} {κ x : ℝ} (hx : 0 < x) :
    recordFun ε N U κ x =
      (H U (predict U (N * x)) - (1 - ε / 8) * G U κ (predict U (N * x))) / Real.sqrt x := by
  unfold recordFun
  simp [not_le.mpr hx]

lemma G_predict_le_mul (hd : 1 ≤ d) {U : Set (Euc d)} (hU : IsFiniteVolOpen U)
    {N κ x : ℝ} (hN : 0 < N) (hκ : 0 ≤ κ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    G U κ (predict U (N * x)) ≤ G U κ (predict U N) * x := by
  unfold G
  have hc : 0 ≤ weylConst 0 d * surfaceRatio 0 d * scaledPerim U κ / ((d : ℝ) / 2 + 1 / 2) := by
    have := weylConst_pos le_rfl d
    have := surfaceRatio_pos le_rfl d
    have := scaledPerim_nonneg U hκ
    positivity
  have hE : 0 < predict U (N * x) := predict_pos hU (mul_pos hN hx0)
  have hT : 0 < predict U N := predict_pos hU hN
  have hET : predict U (N * x) ≤ predict U N := by
    rw [predict_mul hU hN.le hx0.le]
    have hdpos : 0 ≤ (2 : ℝ) / d := by positivity
    exact mul_le_of_le_one_right hT.le (Real.rpow_le_one hx0.le hx1 hdpos)
  have hpow : (predict U (N * x)) ^ ((d : ℝ) / 2 + 1 / 2) ≤
      (predict U N) ^ ((d : ℝ) / 2 + 1 / 2) * x := by
    rw [Real.rpow_add hE, Real.rpow_add hT, predict_mul_rpow_nu hd hU hN.le hx0.le]
    have hhalf : (predict U (N * x)) ^ (1 / 2 : ℝ) ≤ (predict U N) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hE.le hET (by norm_num)
    calc (predict U N) ^ ((d : ℝ) / 2) * x * (predict U (N * x)) ^ (1 / 2 : ℝ)
        ≤ (predict U N) ^ ((d : ℝ) / 2) * x * (predict U N) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hhalf (by positivity)
      _ = (predict U N) ^ ((d : ℝ) / 2) * (predict U N) ^ (1 / 2 : ℝ) * x := by ring
  calc (weylConst 0 d * surfaceRatio 0 d * scaledPerim U κ / ((d : ℝ) / 2 + 1 / 2)) *
          (predict U (N * x)) ^ ((d : ℝ) / 2 + 1 / 2)
      ≤ (weylConst 0 d * surfaceRatio 0 d * scaledPerim U κ / ((d : ℝ) / 2 + 1 / 2)) *
          ((predict U N) ^ ((d : ℝ) / 2 + 1 / 2) * x) := mul_le_mul_of_nonneg_left hpow hc
    _ = (weylConst 0 d * surfaceRatio 0 d * scaledPerim U κ / ((d : ℝ) / 2 + 1 / 2)) *
          (predict U N) ^ ((d : ℝ) / 2 + 1 / 2) * x := by ring

lemma abs_recordFun_le_sqrt (hd : 1 ≤ d) {ε N : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hN : 0 < N) {U : Set (Euc d)} (hU : IsFiniteVolOpen U) {κ : ℝ} (hκ : 0 ≤ κ)
    (hMeans93 : MeansOrderOneBound N U) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |recordFun ε N U κ x| ≤
      (7 * H U (predict U N) + G U κ (predict U N)) * Real.sqrt x := by
  have hT : 0 < predict U N := predict_pos hU hN
  have hHT : 0 < H U (predict U N) := by
    have h1 := (hMeans93 1 ⟨zero_lt_one, le_rfl⟩).1
    simpa using h1
  have hGT : 0 ≤ G U κ (predict U N) := G_nonneg U hκ hT.le
  rcases hx.1.eq_or_lt with rfl | hxpos
  · simp [recordFun]
  · rw [recordFun_pos_eq hxpos]
    have hH := hMeans93 x ⟨hxpos, hx.2⟩
    have hG0 : 0 ≤ (1 - ε / 8) * G U κ (predict U (N * x)) :=
      mul_nonneg (by linarith) (G_nonneg U hκ (predict_pos hU (mul_pos hN hxpos)).le)
    have hGle : (1 - ε / 8) * G U κ (predict U (N * x)) ≤ G U κ (predict U N) * x := by
      calc (1 - ε / 8) * G U κ (predict U (N * x))
          ≤ 1 * G U κ (predict U (N * x)) :=
            mul_le_mul_of_nonneg_right (by linarith)
              (G_nonneg U hκ (predict_pos hU (mul_pos hN hxpos)).le)
        _ = G U κ (predict U (N * x)) := one_mul _
        _ ≤ G U κ (predict U N) * x := G_predict_le_mul hd hU hN hκ hxpos hx.2
    have hnum : |H U (predict U (N * x)) - (1 - ε / 8) * G U κ (predict U (N * x))| ≤
        (7 * H U (predict U N) + G U κ (predict U N)) * x := by
      rw [abs_le]
      constructor <;> nlinarith [hH.1, hH.2, hG0, hGle, hHT, hGT]
    have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
    rw [abs_div, abs_of_pos hsq, div_le_iff₀ hsq]
    calc |H U (predict U (N * x)) - (1 - ε / 8) * G U κ (predict U (N * x))|
        ≤ (7 * H U (predict U N) + G U κ (predict U N)) * x := hnum
      _ = (7 * H U (predict U N) + G U κ (predict U N)) * (Real.sqrt x * Real.sqrt x) := by
          rw [Real.mul_self_sqrt hxpos.le]
      _ = (7 * H U (predict U N) + G U κ (predict U N)) * Real.sqrt x * Real.sqrt x := by ring

lemma continuousOn_recordFun (hd : 1 ≤ d) {ε N : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hN : 0 < N) {U : Set (Euc d)} (hU : IsFiniteVolOpen U) {κ : ℝ} (hκ : 0 ≤ κ)
    (hMeans93 : MeansOrderOneBound N U) :
    ContinuousOn (recordFun ε N U κ) (Icc 0 1) := by
  intro x hx
  rcases hx.1.eq_or_lt with rfl | hxpos
  · rw [Metric.continuousWithinAt_iff]
    intro δ hδ
    let M : ℝ := 7 * H U (predict U N) + G U κ (predict U N) + 1
    have hHT : 0 < H U (predict U N) := by
      have h1 := (hMeans93 1 ⟨zero_lt_one, le_rfl⟩).1
      simpa using h1
    have hGT : 0 ≤ G U κ (predict U N) := G_nonneg U hκ (predict_pos hU hN).le
    have hM : 0 < M := by dsimp [M]; positivity
    refine ⟨(δ / M) ^ 2, by positivity, fun z hz hdist => ?_⟩
    simp only [Real.dist_eq, sub_zero] at hdist ⊢
    have hf0 : recordFun ε N U κ 0 = 0 := by simp [recordFun]
    rw [hf0, sub_zero]
    have habs := abs_recordFun_le_sqrt hd hε0 hε1 hN hU hκ hMeans93 hz
    have hsqz : Real.sqrt z < δ / M := by
      rw [abs_of_nonneg hz.1] at hdist
      calc Real.sqrt z < Real.sqrt ((δ / M) ^ 2) := Real.sqrt_lt_sqrt hz.1 hdist
        _ = δ / M := Real.sqrt_sq (by positivity)
    calc |recordFun ε N U κ z|
        ≤ (7 * H U (predict U N) + G U κ (predict U N)) * Real.sqrt z := habs
      _ ≤ M * Real.sqrt z :=
          mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (Real.sqrt_nonneg z)
      _ < M * (δ / M) := mul_lt_mul_of_pos_left hsqz hM
      _ = δ := mul_div_cancel₀ δ hM.ne'
  · have hT : 0 < predict U N := predict_pos hU hN
    have hpred_cont : ContinuousOn (fun z : ℝ => predict U (N * z)) (Icc 0 1) := by
      have heq : EqOn (fun z : ℝ => predict U (N * z))
          (fun z : ℝ => predict U N * z ^ ((2 : ℝ) / d)) (Icc 0 1) := fun z hz =>
        predict_mul hU hN.le hz.1
      refine ContinuousOn.congr ?_ heq
      exact continuousOn_const.mul (continuousOn_id.rpow_const fun z _ =>
        Or.inr (by positivity))
    have hpred_maps : MapsTo (fun z : ℝ => predict U (N * z)) (Icc 0 1) (Icc 0 (predict U N)) := by
      intro z hz
      dsimp only
      refine ⟨predict_nonneg hU (mul_nonneg hN.le hz.1), ?_⟩
      rw [predict_mul hU hN.le hz.1]
      exact mul_le_of_le_one_right hT.le (Real.rpow_le_one hz.1 hz.2 (by positivity))
    have hH_comp : ContinuousOn (fun z : ℝ => H U (predict U (N * z))) (Icc 0 1) :=
      (continuousOn_H hd hU hT.le).comp hpred_cont hpred_maps
    have hG_cont : ContinuousOn (G U κ) (Icc 0 (predict U N)) := by
      unfold G
      exact continuousOn_const.mul (continuousOn_id.rpow_const fun z _ =>
        Or.inr (by positivity))
    have hG_comp : ContinuousOn (fun z : ℝ => G U κ (predict U (N * z))) (Icc 0 1) :=
      hG_cont.comp hpred_cont hpred_maps
    have hnum_cont : ContinuousWithinAt
        (fun z : ℝ => H U (predict U (N * z)) - (1 - ε / 8) * G U κ (predict U (N * z)))
        (Icc 0 1) x :=
      (hH_comp.sub (continuousOn_const.mul hG_comp)) x hx
    have hdiv_cont : ContinuousWithinAt
        (fun z : ℝ => (H U (predict U (N * z)) - (1 - ε / 8) * G U κ (predict U (N * z))) /
          Real.sqrt z) (Icc 0 1) x :=
      hnum_cont.div (Real.continuous_sqrt.continuousWithinAt) (Real.sqrt_pos.mpr hxpos).ne'
    refine hdiv_cont.congr_of_eventuallyEq ?_ (recordFun_pos_eq hxpos)
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hxpos)] with z hz
    exact recordFun_pos_eq (mem_Ioi.mp hz)

lemma exists_lipschitzOnWith_predict_Icc (hd : 2 ≤ d) {U : Set (Euc d)} (hU : IsFiniteVolOpen U)
    {N a : ℝ} (hN : 0 < N) (ha0 : 0 < a) :
    ∃ C : ℝ≥0, LipschitzOnWith C (fun x : ℝ => predict U (N * x)) (Icc a 1) := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hT : 0 < predict U N := predict_pos hU hN
  let L : ℝ := predict U N * ((2 : ℝ) / d) * a ^ ((2 : ℝ) / d - 1)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hexp_np : (2 : ℝ) / d - 1 ≤ 0 := by
    have hle1 : (2 : ℝ) / d ≤ 1 := (div_le_one hd0).mpr (by exact_mod_cast hd)
    linarith
  have hbound : ∀ x ∈ Icc a 1, ∀ y ∈ Icc a 1, x ≤ y →
      |predict U (N * y) - predict U (N * x)| ≤ L * (y - x) := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · simp
    · have hmvt := (convex_Icc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun z : ℝ => predict U (N * z)) (C := L)
        (fun z (hz : z ∈ Icc x y) => by
          have hz0 : 0 < z := ha0.trans_le (hx.1.trans hz.1)
          exact (hasDerivAt_predict_mul hd1 hU hN hz0).hasDerivWithinAt)
        (fun z (hz : z ∈ Icc x y) => by
          have hza : a ≤ z := hx.1.trans hz.1
          have hz0 : 0 < z := ha0.trans_le hza
          have heq : predict U (N * z) / (((d : ℝ) / 2) * z) =
              predict U N * ((2 : ℝ) / d) * z ^ ((2 : ℝ) / d - 1) := by
            rw [predict_mul hU hN.le hz0.le, Real.rpow_sub hz0, Real.rpow_one]
            field_simp [hz0.ne', hd0.ne']
          rw [heq, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos ha0 hza hexp_np) (by positivity))
        (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy)
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] using hmvt
  refine exists_lipschitzOnWith_of_abs_sub hL fun x hx y hy => ?_
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (predict U (N * x)), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hbound x hx y hy hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hbound y hy x hx hyx

lemma exists_lipschitzOnWith_recordFun (hd : 2 ≤ d) {ε N : ℝ} (hN : 0 < N)
    {U : Set (Euc d)} (hU : IsFiniteVolOpen U) (κ : ℝ) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ∃ C : ℝ≥0, LipschitzOnWith C (recordFun ε N U κ) (Icc a 1) := by
  have hd1 : 1 ≤ d := by omega
  have hT : 0 < predict U N := predict_pos hU hN
  rcases exists_lipschitzOnWith_predict_Icc hd hU hN ha0 with ⟨Cp, hCp⟩
  rcases exists_lipschitzOnWith_H hd1 hU hT.le with ⟨CH, hCH⟩
  have hrho1 : (1 : ℝ) ≤ (d : ℝ) / 2 + 1 / 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rcases exists_lipschitzOnWith_rpow hrho1 hT.le with ⟨CG0, hCG0⟩
  let cG : ℝ := |(1 - ε / 8) *
    (weylConst 0 d * surfaceRatio 0 d * scaledPerim U κ / ((d : ℝ) / 2 + 1 / 2))|
  let g : ℝ → ℝ := fun x => H U (predict U (N * x)) - (1 - ε / 8) * G U κ (predict U (N * x))
  let Lg : ℝ := ((CH : ℝ) + cG * (CG0 : ℝ)) * (Cp : ℝ)
  have hLg : 0 ≤ Lg := by
    dsimp [Lg, cG]
    have := CH.2; have := CG0.2; have := Cp.2
    positivity
  have hmaps : ∀ x ∈ Icc a 1, predict U (N * x) ∈ Icc 0 (predict U N) := by
    intro x hx
    have hx0 : 0 ≤ x := ha0.le.trans hx.1
    refine ⟨predict_nonneg hU (mul_nonneg hN.le hx0), ?_⟩
    rw [predict_mul hU hN.le hx0]
    exact mul_le_of_le_one_right hT.le (Real.rpow_le_one hx0 hx.2 (by positivity))
  have hg_lip : ∀ x ∈ Icc a 1, ∀ y ∈ Icc a 1, |g x - g y| ≤ Lg * |x - y| := by
    intro x hx y hy
    have hpx := hmaps x hx
    have hpy := hmaps y hy
    have h1 := (lipschitzOnWith_iff_dist_le_mul.mp hCp) x hx y hy
    have h2 := (lipschitzOnWith_iff_dist_le_mul.mp hCH) _ hpx _ hpy
    have h3 := (lipschitzOnWith_iff_dist_le_mul.mp hCG0) _ hpx _ hpy
    simp only [Real.dist_eq] at h1 h2 h3
    have hGdiff : |(1 - ε / 8) * G U κ (predict U (N * x)) -
        (1 - ε / 8) * G U κ (predict U (N * y))| ≤
        cG * ((CG0 : ℝ) * |predict U (N * x) - predict U (N * y)|) := by
      unfold G
      have hfac : (1 - ε / 8) *
          ((weylConst 0 d * surfaceRatio 0 d * scaledPerim U κ / ((d : ℝ) / 2 + 1 / 2)) *
            (predict U (N * x)) ^ ((d : ℝ) / 2 + 1 / 2)) -
        (1 - ε / 8) *
          ((weylConst 0 d * surfaceRatio 0 d * scaledPerim U κ / ((d : ℝ) / 2 + 1 / 2)) *
            (predict U (N * y)) ^ ((d : ℝ) / 2 + 1 / 2)) =
        ((1 - ε / 8) *
          (weylConst 0 d * surfaceRatio 0 d * scaledPerim U κ / ((d : ℝ) / 2 + 1 / 2))) *
          ((predict U (N * x)) ^ ((d : ℝ) / 2 + 1 / 2) -
            (predict U (N * y)) ^ ((d : ℝ) / 2 + 1 / 2)) := by ring
      rw [hfac, abs_mul]
      exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    calc |g x - g y|
        = |(H U (predict U (N * x)) - H U (predict U (N * y))) -
            ((1 - ε / 8) * G U κ (predict U (N * x)) -
              (1 - ε / 8) * G U κ (predict U (N * y)))| := by dsimp [g]; ring_nf
      _ ≤ |H U (predict U (N * x)) - H U (predict U (N * y))| +
            |(1 - ε / 8) * G U κ (predict U (N * x)) -
              (1 - ε / 8) * G U κ (predict U (N * y))| := abs_sub _ _
      _ ≤ ((CH : ℝ) + cG * (CG0 : ℝ)) * |predict U (N * x) - predict U (N * y)| := by
            nlinarith [h2, hGdiff]
      _ ≤ ((CH : ℝ) + cG * (CG0 : ℝ)) * ((Cp : ℝ) * |x - y|) :=
            mul_le_mul_of_nonneg_left h1 (by have := CH.2; have := CG0.2; dsimp [cG]; positivity)
      _ = Lg * |x - y| := by dsimp [Lg]; ring
  let Mg : ℝ := |g a| + Lg
  have hMg : 0 ≤ Mg := by dsimp [Mg]; positivity
  have hg_bdd : ∀ y ∈ Icc a 1, |g y| ≤ Mg := by
    intro y hy
    have hya := hg_lip y hy a ⟨le_rfl, ha1⟩
    have hlen : |y - a| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]; linarith [hy.2]
    have htri : |g y| - |g a| ≤ |g y - g a| := abs_sub_abs_le_abs_sub (g y) (g a)
    dsimp [Mg]
    nlinarith
  have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  let Lf : ℝ := Lg / Real.sqrt a + Mg / (2 * a * Real.sqrt a)
  have hLf : 0 ≤ Lf := by dsimp [Lf]; positivity
  refine exists_lipschitzOnWith_of_abs_sub hLf fun x hx y hy => ?_
  have hx0 : 0 < x := ha0.trans_le hx.1
  have hy0 : 0 < y := ha0.trans_le hy.1
  have hsqx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsqy : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
  have hsqxa : Real.sqrt a ≤ Real.sqrt x := Real.sqrt_le_sqrt hx.1
  have hsqya : Real.sqrt a ≤ Real.sqrt y := Real.sqrt_le_sqrt hy.1
  rw [recordFun_pos_eq hx0, recordFun_pos_eq hy0]
  change |g x / Real.sqrt x - g y / Real.sqrt y| ≤ Lf * |x - y|
  have hdecomp : g x / Real.sqrt x - g y / Real.sqrt y =
      (g x - g y) / Real.sqrt x +
        g y * (y - x) / (Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y)) := by
    have hconj : (Real.sqrt y - Real.sqrt x) * (Real.sqrt x + Real.sqrt y) = y - x := by
      nlinarith [Real.sq_sqrt hx0.le, Real.sq_sqrt hy0.le]
    have hsum_ne : Real.sqrt x + Real.sqrt y ≠ 0 := by positivity
    rw [← hconj]
    field_simp [hsqx.ne', hsqy.ne', hsum_ne]
    ring
  rw [hdecomp]
  have hterm1 : |(g x - g y) / Real.sqrt x| ≤ (Lg / Real.sqrt a) * |x - y| := by
    rw [abs_div, abs_of_pos hsqx]
    calc |g x - g y| / Real.sqrt x
        ≤ (Lg * |x - y|) / Real.sqrt x := div_le_div_of_nonneg_right (hg_lip x hx y hy) hsqx.le
      _ ≤ (Lg * |x - y|) / Real.sqrt a :=
          div_le_div_of_nonneg_left (mul_nonneg hLg (abs_nonneg _)) hsqa hsqxa
      _ = (Lg / Real.sqrt a) * |x - y| := by ring
  have hden_ge : 2 * a * Real.sqrt a ≤
      Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y) := by
    have hprod : a ≤ Real.sqrt x * Real.sqrt y := by
      calc a = Real.sqrt a * Real.sqrt a := (Real.mul_self_sqrt ha0.le).symm
        _ ≤ Real.sqrt x * Real.sqrt y := mul_le_mul hsqxa hsqya hsqa.le hsqx.le
    calc 2 * a * Real.sqrt a = a * (2 * Real.sqrt a) := by ring
      _ ≤ (Real.sqrt x * Real.sqrt y) * (Real.sqrt x + Real.sqrt y) :=
          mul_le_mul hprod (by linarith) (by positivity) (by positivity)
  have hterm2 : |g y * (y - x) / (Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y))| ≤
      (Mg / (2 * a * Real.sqrt a)) * |x - y| := by
    rw [abs_div, abs_mul, abs_sub_comm y x,
      abs_of_pos (by positivity : 0 < Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y))]
    calc |g y| * |x - y| / (Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y))
        ≤ (Mg * |x - y|) / (Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hg_bdd y hy) (abs_nonneg _))
            (by positivity)
      _ ≤ (Mg * |x - y|) / (2 * a * Real.sqrt a) :=
          div_le_div_of_nonneg_left (mul_nonneg hMg (abs_nonneg _)) (by positivity) hden_ge
      _ = (Mg / (2 * a * Real.sqrt a)) * |x - y| := by ring
  refine (abs_add_le _ _).trans ?_
  dsimp [Lf]
  linarith

lemma bddAbove_recordFun_Icc (hd : 1 ≤ d) {ε N : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hN : 0 < N) {U : Set (Euc d)} (hU : IsFiniteVolOpen U) {κ : ℝ} (hκ : 0 ≤ κ)
    (hMeans93 : MeansOrderOneBound N U) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    BddAbove (recordFun ε N U κ '' Icc a b) :=
  isCompact_Icc.bddAbove_image
    ((continuousOn_recordFun hd hε0 hε1 hN hU hκ hMeans93).mono (Icc_subset_Icc ha hb))

lemma le_runningMax (hd : 1 ≤ d) {ε N : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hN : 0 < N) {U : Set (Euc d)} (hU : IsFiniteVolOpen U) {κ : ℝ} (hκ : 0 ≤ κ)
    (hMeans93 : MeansOrderOneBound N U) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hx1 : x ≤ 1) :
    recordFun ε N U κ y ≤ runningMax ε N U κ x :=
  le_csSup (bddAbove_recordFun_Icc hd hε0 hε1 hN hU hκ hMeans93 le_rfl hx1)
    ⟨y, ⟨hy0, hyx⟩, rfl⟩

lemma runningMax_zero (ε N : ℝ) (U : Set (Euc d)) (κ : ℝ) :
    runningMax ε N U κ 0 = 0 := by
  unfold runningMax
  simp [recordFun]

lemma monotoneOn_runningMax (hd : 1 ≤ d) {ε N : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hN : 0 < N) {U : Set (Euc d)} (hU : IsFiniteVolOpen U) {κ : ℝ} (hκ : 0 ≤ κ)
    (hMeans93 : MeansOrderOneBound N U) :
    MonotoneOn (runningMax ε N U κ) (Icc 0 1) := by
  intro u hu v hv huv
  unfold runningMax
  exact csSup_le_csSup (bddAbove_recordFun_Icc hd hε0 hε1 hN hU hκ hMeans93 le_rfl hv.2)
    ⟨recordFun ε N U κ 0, 0, ⟨le_rfl, hu.1⟩, rfl⟩
    (image_mono (Icc_subset_Icc_right huv))

lemma runningMax_nonneg (hd : 1 ≤ d) {ε N : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hN : 0 < N) {U : Set (Euc d)} (hU : IsFiniteVolOpen U) {κ : ℝ} (hκ : 0 ≤ κ)
    (hMeans93 : MeansOrderOneBound N U) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ runningMax ε N U κ x := by
  rw [← runningMax_zero ε N U κ]
  exact monotoneOn_runningMax hd hε0 hε1 hN hU hκ hMeans93 ⟨le_rfl, zero_le_one⟩ hx hx.1

lemma runningMax_eq_max (hd : 1 ≤ d) {ε N : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hN : 0 < N) {U : Set (Euc d)} (hU : IsFiniteVolOpen U) {κ : ℝ} (hκ : 0 ≤ κ)
    (hMeans93 : MeansOrderOneBound N U) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    runningMax ε N U κ v =
      max (runningMax ε N U κ u) (sSup (recordFun ε N U κ '' Icc u v)) := by
  unfold runningMax
  rw [← Icc_union_Icc_eq_Icc hu huv, image_union]
  exact csSup_union
    (bddAbove_recordFun_Icc hd hε0 hε1 hN hU hκ hMeans93 le_rfl (huv.trans hv))
    (nonempty_Icc.mpr hu |>.image _)
    (bddAbove_recordFun_Icc hd hε0 hε1 hN hU hκ hMeans93 hu hv)
    (nonempty_Icc.mpr huv |>.image _)

lemma exists_lipschitzOnWith_runningMax (hd : 2 ≤ d) {ε N : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hN : 0 < N) {U : Set (Euc d)} (hU : IsFiniteVolOpen U) {κ : ℝ} (hκ : 0 ≤ κ)
    (hMeans93 : MeansOrderOneBound N U) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ∃ C : ℝ≥0, LipschitzOnWith C (runningMax ε N U κ) (Icc a 1) := by
  have hd1 : 1 ≤ d := by omega
  rcases exists_lipschitzOnWith_recordFun hd (ε := ε) hN hU κ ha0 ha1 with ⟨Cf, hCf⟩
  have hCf' := lipschitzOnWith_iff_dist_le_mul.mp hCf
  have hbound : ∀ u ∈ Icc a 1, ∀ v ∈ Icc a 1, u ≤ v →
      |runningMax ε N U κ v - runningMax ε N U κ u| ≤ (Cf : ℝ) * (v - u) := by
    intro u hu v hv huv
    have hu0 : 0 ≤ u := ha0.le.trans hu.1
    have hv0 : 0 ≤ v := ha0.le.trans hv.1
    have hmono := monotoneOn_runningMax hd1 hε0 hε1 hN hU hκ hMeans93 ⟨hu0, hu.2⟩ ⟨hv0, hv.2⟩ huv
    rw [abs_of_nonneg (sub_nonneg.mpr hmono), sub_le_iff_le_add']
    rw [runningMax_eq_max hd1 hε0 hε1 hN hU hκ hMeans93 hu0 huv hv.2]
    refine max_le (le_add_of_nonneg_right (mul_nonneg Cf.2 (sub_nonneg.mpr huv))) ?_
    refine csSup_le (nonempty_Icc.mpr huv |>.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    have hya : y ∈ Icc a 1 := ⟨hu.1.trans hy.1, hy.2.trans hv.2⟩
    have hfy := hCf' y hya u hu
    simp only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)] at hfy
    have hfu : recordFun ε N U κ u ≤ runningMax ε N U κ u :=
      le_runningMax hd1 hε0 hε1 hN hU hκ hMeans93 hu0 le_rfl hu.2
    have hsub : y - u ≤ v - u := by linarith [hy.2]
    have hmul : (Cf : ℝ) * (y - u) ≤ (Cf : ℝ) * (v - u) :=
      mul_le_mul_of_nonneg_left hsub Cf.2
    have hfy' : recordFun ε N U κ y - recordFun ε N U κ u ≤ (Cf : ℝ) * (y - u) :=
      (le_abs_self _).trans hfy
    linarith
  refine exists_lipschitzOnWith_of_abs_sub Cf.2 fun x hx y hy => ?_
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (runningMax ε N U κ x), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hbound x hx y hy hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hbound y hy x hx hyx

lemma runningMax_x0_le {ε N : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hN : 0 < N) {U : Set (Euc d)} (hU : IsFiniteVolOpen U) {κ : ℝ} (hκ : 0 ≤ κ)
    (hMeans93 : MeansOrderOneBound N U) :
    runningMax ε N U κ (x0 ε) ≤ (ε / 8) * H U (predict U N) / 16 := by
  rcases x0_bounds hε0 hε1 with ⟨hx0_pos, hx0_lt1, hsq_x0⟩
  have hHT : 0 < H U (predict U N) := by
    have h1 := (hMeans93 1 ⟨zero_lt_one, le_rfl⟩).1
    simpa using h1
  unfold runningMax
  refine csSup_le (nonempty_Icc.mpr hx0_pos.le |>.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  rcases hy.1.eq_or_lt with rfl | hypos
  · simp [recordFun]
    positivity
  · rw [recordFun_pos_eq hypos]
    have hHy := (hMeans93 y ⟨hypos, hy.2.trans hx0_lt1.le⟩).2
    have hGy : 0 ≤ (1 - ε / 8) * G U κ (predict U (N * y)) :=
      mul_nonneg (by linarith) (G_nonneg U hκ (predict_pos hU (mul_pos hN hypos)).le)
    have hsqy : 0 < Real.sqrt y := Real.sqrt_pos.mpr hypos
    have hsq_le : Real.sqrt y ≤ Real.sqrt (x0 ε) := Real.sqrt_le_sqrt hy.2
    calc (H U (predict U (N * y)) - (1 - ε / 8) * G U κ (predict U (N * y))) / Real.sqrt y
        ≤ (7 * y * H U (predict U N)) / Real.sqrt y :=
          div_le_div_of_nonneg_right (by linarith) hsqy.le
      _ = 7 * Real.sqrt y * H U (predict U N) := by
          rw [div_eq_iff hsqy.ne']
          nlinarith [Real.mul_self_sqrt hypos.le]
      _ ≤ 7 * Real.sqrt (x0 ε) * H U (predict U N) := by nlinarith
      _ = (ε / 8) * H U (predict U N) / 16 := by rw [hsq_x0]; ring

lemma runningMax_one_ge (hd : 2 ≤ d) {ε N : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hN : 0 < N) {U : Set (Euc d)} (hU : IsFiniteVolOpen U) {κ : ℝ} (hκ : 0 ≤ κ)
    (hAver : AveragingBound ε N U κ) (hMeans93 : MeansOrderOneBound N U) :
    (ε / 8) * H U (predict U N) / 8 ≤ runningMax ε N U κ 1 := by
  have hd1 : 1 ≤ d := by omega
  let T : ℝ := predict U N
  let A : ℝ := H U T
  let a : ℝ := ε / 8
  have hT : 0 < T := predict_pos hU hN
  have hA : 0 < A := by
    have h1 := (hMeans93 1 ⟨zero_lt_one, le_rfl⟩).1
    dsimp [A, T]; simpa using h1
  have hGT : 0 ≤ G U κ T := G_nonneg U hκ hT.le
  have hm1_first : A - G U κ T ≤ runningMax ε N U κ 1 := by
    have hf1 : recordFun ε N U κ 1 = A - (1 - a) * G U κ T := by
      rw [recordFun_pos_eq zero_lt_one]
      simp [A, T, a]
    have hle := le_runningMax hd1 hε0 hε1 hN hU hκ hMeans93 zero_le_one le_rfl le_rfl
    rw [hf1] at hle
    have ha0 : 0 < a := by dsimp [a]; positivity
    nlinarith
  have hm1_second : (a / 2) * (((d : ℝ) / 4 + 1) / ((d : ℝ) / 2 + 1 / 2 + 1)) * G U κ T ≤
      runningMax ε N U κ 1 := by
    have hpt : ∀ t ∈ Icc (0 : ℝ) T,
        H U t - (1 - a) * G U κ t ≤ runningMax ε N U κ 1 * (t / T) ^ ((d : ℝ) / 4) := by
      intro t ht
      rcases ht.1.eq_or_lt with rfl | htpos
      · have hH0 : H U 0 = 0 := by
          unfold H
          rw [Real.zero_rpow (by positivity), mul_zero, zero_mul]
        have hG0 : G U κ 0 = 0 := by
          unfold G
          rw [Real.zero_rpow (by positivity), mul_zero]
        have hr0 : (0 / T) ^ ((d : ℝ) / 4) = 0 := by
          have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
          rw [zero_div, Real.zero_rpow (by linarith)]
        rw [hH0, hG0, hr0]
        simp
      · let x : ℝ := (t / T) ^ ((d : ℝ) / 2)
        have hxpos : 0 < x := Real.rpow_pos_of_pos (div_pos htpos hT) _
        have hx1 : x ≤ 1 := Real.rpow_le_one (div_nonneg htpos.le hT.le)
          ((div_le_one hT).mpr ht.2) (by positivity)
        have hEx : predict U (N * x) = t := by
          rw [predict_mul hU hN.le hxpos.le]
          dsimp [x, T]
          have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
          rw [← Real.rpow_mul (div_nonneg htpos.le hT.le),
            show ((d : ℝ) / 2) * ((2 : ℝ) / d) = 1 by field_simp, Real.rpow_one,
            mul_div_cancel₀ _ hT.ne']
        have hsqx : Real.sqrt x = (t / T) ^ ((d : ℝ) / 4) := by
          dsimp [x]
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (div_nonneg htpos.le hT.le)]
          congr 1; ring
        have hfx := le_runningMax hd1 hε0 hε1 hN hU hκ hMeans93 hxpos.le hx1 le_rfl
        rw [recordFun_pos_eq hxpos, hEx, div_le_iff₀ (Real.sqrt_pos.mpr hxpos), hsqx] at hfx
        exact hfx
    have hH_int : IntervalIntegrable (H U) volume 0 T :=
      (continuousOn_H hd1 hU hT.le).intervalIntegrable_of_Icc hT.le
    have hG_cont : ContinuousOn (G U κ) (Icc 0 T) := by
      unfold G
      exact continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ => Or.inr (by positivity))
    have hG_int : IntervalIntegrable (G U κ) volume 0 T :=
      hG_cont.intervalIntegrable_of_Icc hT.le
    have hr_cont : ContinuousOn (fun t : ℝ => runningMax ε N U κ 1 * (t / T) ^ ((d : ℝ) / 4))
        (Icc 0 T) :=
      continuousOn_const.mul ((continuousOn_id.div_const T).rpow_const fun _ _ =>
        Or.inr (by positivity))
    have hr_int : IntervalIntegrable
        (fun t : ℝ => runningMax ε N U κ 1 * (t / T) ^ ((d : ℝ) / 4)) volume 0 T :=
      hr_cont.intervalIntegrable_of_Icc hT.le
    have hint_le : (∫ t in (0 : ℝ)..T, (H U t - (1 - a) * G U κ t)) ≤
        ∫ t in (0 : ℝ)..T, runningMax ε N U κ 1 * (t / T) ^ ((d : ℝ) / 4) :=
      intervalIntegral.integral_mono_on hT.le (hH_int.sub (hG_int.const_mul (1 - a))) hr_int hpt
    rw [intervalIntegral.integral_sub hH_int (hG_int.const_mul (1 - a)),
      intervalIntegral.integral_const_mul] at hint_le
    have hAver' : (1 - a / 2) * (∫ t in (0 : ℝ)..T, G U κ t) ≤ ∫ t in (0 : ℝ)..T, H U t := hAver
    have hG_lower : (a / 2) * (∫ t in (0 : ℝ)..T, G U κ t) ≤
        ∫ t in (0 : ℝ)..T, runningMax ε N U κ 1 * (t / T) ^ ((d : ℝ) / 4) := by
      linarith
    have hG_eval : (∫ t in (0 : ℝ)..T, G U κ t) =
        T / ((d : ℝ) / 2 + 1 / 2 + 1) * G U κ T := by
      unfold G
      have hgt : (-1 : ℝ) < (d : ℝ) / 2 + 1 / 2 := by
        have : (0 : ℝ) ≤ d := by positivity
        linarith
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hgt),
        Real.zero_rpow (by positivity), sub_zero]
      have hpow : T ^ ((d : ℝ) / 2 + 1 / 2 + 1) = T * T ^ ((d : ℝ) / 2 + 1 / 2) := by
        rw [Real.rpow_add_one hT.ne']; ring
      rw [hpow]
      ring
    have hr_eval : (∫ t in (0 : ℝ)..T, runningMax ε N U κ 1 * (t / T) ^ ((d : ℝ) / 4)) =
        runningMax ε N U κ 1 * (T / ((d : ℝ) / 4 + 1)) := by
      have heq : EqOn (fun t : ℝ => runningMax ε N U κ 1 * (t / T) ^ ((d : ℝ) / 4))
          (fun t : ℝ => (runningMax ε N U κ 1 * (T ^ ((d : ℝ) / 4))⁻¹) * t ^ ((d : ℝ) / 4))
          (uIcc 0 T) := by
        intro t ht
        dsimp only
        rw [uIcc_of_le hT.le] at ht
        rw [Real.div_rpow ht.1 hT.le, div_eq_mul_inv]
        ring
      have hgt : (-1 : ℝ) < (d : ℝ) / 4 := by
        have : (0 : ℝ) ≤ d := by positivity
        linarith
      have hne0 : (d : ℝ) / 4 + 1 ≠ 0 := by linarith
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl hgt), Real.zero_rpow hne0, sub_zero,
        Real.rpow_add_one hT.ne']
      have hTp : 0 < T ^ ((d : ℝ) / 4) := Real.rpow_pos_of_pos hT _
      field_simp [hTp.ne']
    rw [hG_eval, hr_eval] at hG_lower
    have hden_pos : 0 < T / ((d : ℝ) / 4 + 1) := by positivity
    rw [mul_comm (runningMax ε N U κ 1), ← div_le_iff₀' hden_pos] at hG_lower
    refine le_trans ?_ hG_lower
    have h1 : (0 : ℝ) < (d : ℝ) / 4 + 1 := by positivity
    have h2 : (0 : ℝ) < (d : ℝ) / 2 + 1 / 2 + 1 := by positivity
    apply le_of_eq
    field_simp [hT.ne', h1.ne', h2.ne']
  by_cases hcase : 2 * G U κ T ≤ A
  · have ha_small : a / 8 ≤ 1 / 2 := by dsimp [a]; linarith
    calc a * A / 8 ≤ (1 / 2) * A := by nlinarith
      _ ≤ A - G U κ T := by linarith
      _ ≤ runningMax ε N U κ 1 := hm1_first
  · push Not at hcase
    have hrat : 1 / 2 ≤ ((d : ℝ) / 4 + 1) / ((d : ℝ) / 2 + 1 / 2 + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have ha_pos : 0 < a := by dsimp [a]; positivity
    calc a * A / 8
        ≤ (a / 2) * (1 / 2) * G U κ T := by nlinarith
      _ ≤ (a / 2) * (((d : ℝ) / 4 + 1) / ((d : ℝ) / 2 + 1 / 2 + 1)) * G U κ T :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat (by positivity)) hGT
      _ ≤ runningMax ε N U κ 1 := hm1_second

lemma recordSet_eq_and_pos (hd : 1 ≤ d) {ε N : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hN : 0 < N) {U : Set (Euc d)} (hU : IsFiniteVolOpen U) {κ : ℝ} (hκ : 0 ≤ κ)
    (hMeans93 : MeansOrderOneBound N U) {x : ℝ} (hx : x ∈ recordSet ε N U κ) :
    runningMax ε N U κ x = recordFun ε N U κ x ∧
      0 < recordFun ε N U κ x ∧
      deriv (runningMax ε N U κ) x = deriv (recordFun ε N U κ) x := by
  rcases hx with ⟨hxIoo, _hreg, hf_diff, hm_diff, hm'_pos⟩
  rcases x0_bounds hε0 hε1 with ⟨hx0_pos, _hx0_lt1, _⟩
  have hx0 : 0 < x := hx0_pos.trans hxIoo.1
  have hx1 : x < 1 := hxIoo.2
  have hm_pos : 0 < runningMax ε N U κ x := by
    have hm_nn := runningMax_nonneg hd hε0 hε1 hN hU hκ hMeans93 ⟨hx0.le, hx1.le⟩
    rcases hm_nn.eq_or_lt with hzero | hpos
    · exfalso
      let y : ℕ → ℝ := fun n => x - x / ((n : ℝ) + 2)
      have hy_mem : ∀ n : ℕ, y n ∈ Ioo 0 x := fun n => by
        dsimp [y]
        have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hdiv : x / ((n : ℝ) + 2) < x := div_lt_self hx0 hn
        have hdiv_pos : 0 < x / ((n : ℝ) + 2) := by positivity
        exact ⟨by linarith, by linarith⟩
      have hy_tend : Tendsto y atTop (𝓝[≠] x) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n => (hy_mem n).2.ne⟩
        have hdiv0 : Tendsto (fun n : ℕ => x / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          have ht1 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
            tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
          simpa using tendsto_const_nhds.div_atTop ht1
        simpa using tendsto_const_nhds.sub hdiv0
      have hslope_tend := (hasDerivAt_iff_tendsto_slope.mp hm_diff.hasDerivAt).comp hy_tend
      have hslope_zero : (slope (runningMax ε N U κ) x ∘ y) = fun _ : ℕ => (0 : ℝ) := by
        ext n
        have hyn := hy_mem n
        have hmy_nn := runningMax_nonneg hd hε0 hε1 hN hU hκ hMeans93
          ⟨hyn.1.le, hyn.2.le.trans hx1.le⟩
        have hmy_le := monotoneOn_runningMax hd hε0 hε1 hN hU hκ hMeans93
          ⟨hyn.1.le, hyn.2.le.trans hx1.le⟩ ⟨hx0.le, hx1.le⟩ hyn.2.le
        have hmy0 : runningMax ε N U κ (y n) = 0 := by linarith
        simp [slope, Function.comp_apply, hmy0, ← hzero]
      rw [hslope_zero] at hslope_tend
      have hd0 : deriv (runningMax ε N U κ) x = 0 :=
        tendsto_nhds_unique hslope_tend tendsto_const_nhds
      linarith
    · exact hpos
  have hmf_eq : runningMax ε N U κ x = recordFun ε N U κ x := by
    have hle := le_runningMax hd hε0 hε1 hN hU hκ hMeans93 hx0.le le_rfl hx1.le
    rcases hle.eq_or_lt with heq | hlt
    · exact heq.symm
    · exfalso
      let c : ℝ := (recordFun ε N U κ x + runningMax ε N U κ x) / 2
      have hcont_at : ContinuousAt (recordFun ε N U κ) x :=
        ((continuousOn_recordFun hd hε0 hε1 hN hU hκ hMeans93) x ⟨hx0.le, hx1.le⟩).continuousAt
          (Icc_mem_nhds hx0 hx1)
      have hlt_c : recordFun ε N U κ x < c := by dsimp [c]; linarith
      have hc_lt : c < runningMax ε N U κ x := by dsimp [c]; linarith
      rcases Metric.eventually_nhds_iff.mp (hcont_at.eventually (gt_mem_nhds hlt_c)) with
        ⟨δ0, hδ0, hball⟩
      let δ : ℝ := min (δ0 / 2) (min (x / 2) ((1 - x) / 2))
      have hδ : 0 < δ := by
        dsimp [δ]
        refine lt_min (by positivity) (lt_min (by positivity) (by linarith))
      have hδ_left : 0 < x - δ := by
        have : δ ≤ x / 2 := (min_le_right _ _).trans (min_le_left _ _)
        linarith
      have hδ_right : x + δ < 1 := by
        have : δ ≤ (1 - x) / 2 := (min_le_right _ _).trans (min_le_right _ _)
        linarith
      have hfc : ∀ y ∈ Icc (x - δ) (x + δ), recordFun ε N U κ y ≤ c := by
        intro y hy
        have hdist : dist y x < δ0 := by
          rw [Real.dist_eq, abs_lt]
          have : δ ≤ δ0 / 2 := min_le_left _ _
          exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
        exact (hball hdist).le
      have hsplit_x := runningMax_eq_max hd hε0 hε1 hN hU hκ hMeans93
        hδ_left.le (by linarith) hx1.le
      have hsup_x_le : sSup (recordFun ε N U κ '' Icc (x - δ) x) ≤ c := by
        refine csSup_le (nonempty_Icc.mpr (by linarith) |>.image _) ?_
        rintro _ ⟨y, hy, rfl⟩
        exact hfc y ⟨hy.1, by linarith [hy.2]⟩
      have hm_left : runningMax ε N U κ (x - δ) = runningMax ε N U κ x := by
        rcases max_choice (runningMax ε N U κ (x - δ))
          (sSup (recordFun ε N U κ '' Icc (x - δ) x)) with h1 | h2
        · linarith [hsplit_x, h1]
        · linarith [hsplit_x, h2, hsup_x_le, hc_lt]
      have hev_const : runningMax ε N U κ =ᶠ[𝓝 x] fun _ => runningMax ε N U κ x := by
        filter_upwards [isOpen_Ioo.mem_nhds
          (⟨by linarith, by linarith⟩ : x ∈ Ioo (x - δ) (x + δ))] with z hz
        have hsplit_z := runningMax_eq_max hd hε0 hε1 hN hU hκ hMeans93
          hδ_left.le hz.1.le (hz.2.le.trans hδ_right.le)
        have hsup_z_le : sSup (recordFun ε N U κ '' Icc (x - δ) z) ≤ c := by
          refine csSup_le (nonempty_Icc.mpr hz.1.le |>.image _) ?_
          rintro _ ⟨y, hy, rfl⟩
          exact hfc y ⟨hy.1, hy.2.trans hz.2.le⟩
        rw [hsplit_z, hm_left]
        exact max_eq_left (hsup_z_le.trans hc_lt.le)
      have hd0 : deriv (runningMax ε N U κ) x = 0 := by
        rw [hev_const.deriv_eq, deriv_const]
      linarith
  have hderiv_eq : deriv (runningMax ε N U κ) x = deriv (recordFun ε N U κ) x := by
    have hmin : IsLocalMin (fun y : ℝ => runningMax ε N U κ y - recordFun ε N U κ y) x := by
      filter_upwards [isOpen_Ioo.mem_nhds (⟨hx0, hx1⟩ : x ∈ Ioo 0 1)] with y hy
      rw [hmf_eq, sub_self]
      exact sub_nonneg.mpr (le_runningMax hd hε0 hε1 hN hU hκ hMeans93 hy.1.le le_rfl hy.2.le)
    have hd_sub := hmin.deriv_eq_zero
    have hd_calc := (hm_diff.hasDerivAt.sub hf_diff.hasDerivAt).deriv
    change deriv (fun y : ℝ => runningMax ε N U κ y - recordFun ε N U κ y) x = _ at hd_calc
    linarith
  exact ⟨hmf_eq, hmf_eq ▸ hm_pos, hderiv_eq⟩

lemma deficit_zero_le_of_means (hd : 1 ≤ d) {ε N : ℝ} (hN : 0 < N)
    {U : Set (Euc d)} (hU : IsFiniteVolOpen U)
    (hMeans81 : MeansCountBound ε N U) (hMeans32 : MeansLossBound N U)
    {x : ℝ} (hx0 : 0 < x) (hx : x ∈ Ioo (x0 ε) 1) :
    deficit U 0 (predict U (N * x)) ≤
      32 * (predict U N / predict U (N * x)) * deficit U 1 (predict U N) := by
  let E : ℝ := predict U (N * x)
  let T : ℝ := predict U N
  have hE : 0 < E := predict_pos hU (mul_pos hN hx0)
  have hT : 0 < T := predict_pos hU hN
  have hET : E ≤ T := by
    have h := (strictMonoOn_predict_mul hd hU hN hx0 (zero_lt_one : (0 : ℝ) < 1) hx.2).le
    simpa [E, T] using h
  have hs : 0 < ((d : ℝ) + 2) / (12 * T) := by positivity
  have hst : ((d : ℝ) + 2) / (12 * T) ≤ ((d : ℝ) + 2) / (12 * E) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hscale := loss_ratio U hs hst
  have hrat : (((d : ℝ) + 2) / (12 * E)) / (((d : ℝ) + 2) / (12 * T)) = T / E := by
    have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
    field_simp [hE.ne', hT.ne', hd2.ne']
  rw [hrat] at hscale
  calc deficit U 0 E
      ≤ 32 * loss U (((d : ℝ) + 2) / (12 * E)) := hMeans81 x hx
    _ ≤ 32 * ((T / E) * loss U (((d : ℝ) + 2) / (12 * T))) := by linarith
    _ ≤ 32 * ((T / E) * deficit U 1 T) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hMeans32 (by positivity)) (by norm_num)
    _ = 32 * (T / E) * deficit U 1 T := by ring

lemma deriv_runningMax_le_on_recordSet (hd : 2 ≤ d) {ε N : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hN : 0 < N) {U : Set (Euc d)} (hU : IsFiniteVolOpen U) {κ : ℝ} (hκ : 0 ≤ κ)
    (hMeans93 : MeansOrderOneBound N U) (hMeans81 : MeansCountBound ε N U)
    (hMeans32 : MeansLossBound N U) {x : ℝ} (hx : x ∈ recordSet ε N U κ) :
    deriv (runningMax ε N U κ) x ≤ 64 * H U (predict U N) * x ^ (-(1 / 2 : ℝ)) := by
  have hd1 : 1 ≤ d := by omega
  rcases recordSet_eq_and_pos hd1 hε0 hε1 hN hU hκ hMeans93 hx with ⟨_hmf, hf_pos, hderiv_eq⟩
  rcases hx with ⟨hxIoo, hreg, _hf_diff, _hm_diff, _hm'_pos⟩
  rcases x0_bounds hε0 hε1 with ⟨hx0_pos, _, _⟩
  have hx0 : 0 < x := hx0_pos.trans hxIoo.1
  let E : ℝ := predict U (N * x)
  let T : ℝ := predict U N
  have hE : 0 < E := predict_pos hU (mul_pos hN hx0)
  have hT : 0 < T := predict_pos hU hN
  have hsqx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hd_pred : HasDerivAt (fun z : ℝ => predict U (N * z)) (E / (((d : ℝ) / 2) * x)) x :=
    hasDerivAt_predict_mul hd1 hU hN hx0
  have hd_H : HasDerivAt (fun z : ℝ => H U (predict U (N * z)))
      ((weylConst 0 d * E ^ ((d : ℝ) / 2) * deficit U 0 E) * (E / (((d : ℝ) / 2) * x))) x := by
    simpa [Function.comp_def] using (hasDerivAt_H hd1 hU hE hreg).comp x hd_pred
  let cG : ℝ := weylConst 0 d * surfaceRatio 0 d * scaledPerim U κ / ((d : ℝ) / 2 + 1 / 2)
  have hcG : 0 ≤ cG := by
    dsimp [cG]
    have := weylConst_pos le_rfl d
    have := surfaceRatio_pos le_rfl d
    have := scaledPerim_nonneg U hκ
    positivity
  have hd_G_E : HasDerivAt (G U κ) (cG * (((d : ℝ) / 2 + 1 / 2) * E ^ ((d : ℝ) / 2 - 1 / 2))) E := by
    unfold G
    have hr := Real.hasDerivAt_rpow_const (x := E) (p := (d : ℝ) / 2 + 1 / 2) (Or.inl hE.ne')
    have hexp : (d : ℝ) / 2 + 1 / 2 - 1 = (d : ℝ) / 2 - 1 / 2 := by ring
    rw [hexp] at hr
    exact hr.const_mul cG
  have hd_G : HasDerivAt (fun z : ℝ => (1 - ε / 8) * G U κ (predict U (N * z)))
      ((1 - ε / 8) * (cG * (((d : ℝ) / 2 + 1 / 2) * E ^ ((d : ℝ) / 2 - 1 / 2))) *
        (E / (((d : ℝ) / 2) * x))) x := by
    simpa [mul_assoc] using (hd_G_E.comp x hd_pred).const_mul (1 - ε / 8)
  let N_x : ℝ := H U E - (1 - ε / 8) * G U κ E
  have hNx_pos : 0 < N_x := by
    rw [recordFun_pos_eq hx0] at hf_pos
    exact (div_pos_iff_of_pos_right hsqx).mp hf_pos
  let N'_x : ℝ := (weylConst 0 d * E ^ ((d : ℝ) / 2) * deficit U 0 E) *
      (E / (((d : ℝ) / 2) * x)) -
    (1 - ε / 8) * (cG * (((d : ℝ) / 2 + 1 / 2) * E ^ ((d : ℝ) / 2 - 1 / 2))) *
      (E / (((d : ℝ) / 2) * x))
  have hd_num : HasDerivAt
      (fun z : ℝ => H U (predict U (N * z)) - (1 - ε / 8) * G U κ (predict U (N * z)))
      N'_x x := hd_H.sub hd_G
  have hd_sqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x :=
    Real.hasDerivAt_sqrt hx0.ne'
  have hd_quot := hd_num.div hd_sqrt hsqx.ne'
  have hev_f : recordFun ε N U κ =ᶠ[𝓝 x]
      fun z : ℝ => (H U (predict U (N * z)) - (1 - ε / 8) * G U κ (predict U (N * z))) /
        Real.sqrt z := by
    filter_upwards [isOpen_Ioi.mem_nhds hx0] with z hz
    exact recordFun_pos_eq (mem_Ioi.mp hz)
  have hdf : deriv (recordFun ε N U κ) x =
      (N'_x * Real.sqrt x - N_x * (1 / (2 * Real.sqrt x))) / (Real.sqrt x) ^ 2 :=
    (hd_quot.congr_of_eventuallyEq hev_f).deriv
  rw [hderiv_eq, hdf, Real.sq_sqrt hx0.le]
  have hdrop : (N'_x * Real.sqrt x - N_x * (1 / (2 * Real.sqrt x))) / x ≤ N'_x / Real.sqrt x := by
    have hpos2 : 0 ≤ N_x * (1 / (2 * Real.sqrt x)) := by positivity
    calc (N'_x * Real.sqrt x - N_x * (1 / (2 * Real.sqrt x))) / x
        ≤ (N'_x * Real.sqrt x) / x := div_le_div_of_nonneg_right (by linarith) hx0.le
      _ = N'_x / Real.sqrt x := by
          rw [div_eq_div_iff hx0.ne' hsqx.ne', mul_assoc, Real.mul_self_sqrt hx0.le]
  have hG'_nn : 0 ≤ (1 - ε / 8) * (cG * (((d : ℝ) / 2 + 1 / 2) * E ^ ((d : ℝ) / 2 - 1 / 2))) *
      (E / (((d : ℝ) / 2) * x)) := by
    have h1a : 0 ≤ 1 - ε / 8 := by linarith
    positivity
  have hN'_le : N'_x ≤ (weylConst 0 d * T ^ ((d : ℝ) / 2) * E / ((d : ℝ) / 2)) * deficit U 0 E := by
    have hEnu : E ^ ((d : ℝ) / 2) = T ^ ((d : ℝ) / 2) * x :=
      predict_mul_rpow_nu hd1 hU hN.le hx0.le
    have h1 : N'_x ≤ (weylConst 0 d * E ^ ((d : ℝ) / 2) * deficit U 0 E) *
        (E / (((d : ℝ) / 2) * x)) := by dsimp [N'_x]; linarith
    refine h1.trans (le_of_eq ?_)
    rw [hEnu]
    have hd0 : (d : ℝ) / 2 ≠ 0 := by
      have : (0 : ℝ) < d := by exact_mod_cast hd1
      positivity
    field_simp [hx0.ne', hd0]
  have hF0_le := deficit_zero_le_of_means hd1 hN hU hMeans81 hMeans32 hx0 hxIoo
  have hHT : 0 < H U T := by
    have h1 := (hMeans93 1 ⟨zero_lt_one, le_rfl⟩).1
    dsimp [T]; simpa using h1
  have hF1T_pos : 0 < deficit U 1 T := by
    unfold H at hHT
    have hw : 0 < weylConst 1 d * T ^ ((d : ℝ) / 2 + 1) := by
      have := weylConst_pos zero_le_one d
      positivity
    exact (mul_pos_iff_of_pos_left hw).mp hHT
  have hN'_le2 : N'_x ≤ 64 * H U T := by
    have hcpos : 0 ≤ weylConst 0 d * T ^ ((d : ℝ) / 2) * E / ((d : ℝ) / 2) := by
      have := weylConst_pos le_rfl d
      positivity
    calc N'_x
        ≤ (weylConst 0 d * T ^ ((d : ℝ) / 2) * E / ((d : ℝ) / 2)) * deficit U 0 E := hN'_le
      _ ≤ (weylConst 0 d * T ^ ((d : ℝ) / 2) * E / ((d : ℝ) / 2)) *
            (32 * (T / E) * deficit U 1 T) :=
          mul_le_mul_of_nonneg_left hF0_le hcpos
      _ = 32 * (((d : ℝ) / 2 + 1) / ((d : ℝ) / 2)) * H U T := by
          unfold H
          rw [weylConst_zero_eq_mul_one d, Real.rpow_add_one hT.ne']
          have hd0 : (d : ℝ) / 2 ≠ 0 := by
            have : (0 : ℝ) < d := by exact_mod_cast hd1
            positivity
          field_simp [hE.ne', hd0]
      _ ≤ 64 * H U T := by
          have hnu : 1 ≤ (d : ℝ) / 2 := by
            have : (2 : ℝ) ≤ d := by exact_mod_cast hd
            linarith
          have hrat : ((d : ℝ) / 2 + 1) / ((d : ℝ) / 2) ≤ 2 := by
            rw [div_le_iff₀ (by positivity)]
            linarith
          nlinarith
  have hrpow_inv : x ^ (-(1 / 2 : ℝ)) = (Real.sqrt x)⁻¹ := by
    rw [Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow]
  rw [hrpow_inv, ← div_eq_mul_inv]
  exact hdrop.trans (div_le_div_of_nonneg_right hN'_le2 hsqx.le)

lemma measurableSet_recordSet (ε N : ℝ) (U : Set (Euc d)) (κ : ℝ) :
    MeasurableSet (recordSet ε N U κ) := by
  have hm_pred : Measurable fun x : ℝ => predict U (N * x) := by
    unfold predict
    exact ((measurable_const.mul measurable_id).div_const _).pow_const _
  have hm_reg : MeasurableSet {x : ℝ | Regular U (predict U (N * x))} := by
    have heq : {x : ℝ | Regular U (predict U (N * x))} =
        ⋂ k : ℕ, (fun x : ℝ => predict U (N * x)) ⁻¹' ({dirichletEig0 U k}ᶜ) := by
      ext x
      simp only [Regular, mem_ofPred_eq, mem_iInter, mem_preimage, mem_compl_iff,
        mem_singleton_iff, ne_comm]
    rw [heq]
    exact MeasurableSet.iInter fun k => hm_pred (isClosed_singleton.isOpen_compl.measurableSet)
  have hm_df : MeasurableSet {x : ℝ | DifferentiableAt ℝ (recordFun ε N U κ) x} :=
    measurableSet_of_differentiableAt ℝ (recordFun ε N U κ)
  have hm_dm : MeasurableSet {x : ℝ | DifferentiableAt ℝ (runningMax ε N U κ) x} :=
    measurableSet_of_differentiableAt ℝ (runningMax ε N U κ)
  have hm_pos : MeasurableSet {x : ℝ | 0 < deriv (runningMax ε N U κ) x} :=
    (measurable_deriv (runningMax ε N U κ)) isOpen_Ioi.measurableSet
  have hset : recordSet ε N U κ =
      Ioo (x0 ε) 1 ∩ ({x : ℝ | Regular U (predict U (N * x))} ∩
        ({x : ℝ | DifferentiableAt ℝ (recordFun ε N U κ) x} ∩
          ({x : ℝ | DifferentiableAt ℝ (runningMax ε N U κ) x} ∩
            {x : ℝ | 0 < deriv (runningMax ε N U κ) x}))) := by
    ext x; rfl
  rw [hset]
  exact measurableSet_Ioo.inter (hm_reg.inter (hm_df.inter (hm_dm.inter hm_pos)))

lemma recordSet_subset (ε N : ℝ) (U : Set (Euc d)) (κ : ℝ) :
    recordSet ε N U κ ⊆ Ioo (x0 ε) 1 := fun _ hx => hx.1

/-- Bathtub / Hardy--Littlewood rearrangement inequality for `x^{-1/2}` on `R ⊆ (a, 1)` (`a > 0`):
`∫_R x^{-1/2} dx ≤ 2 √|R|`. -/
lemma setIntegral_inv_sqrt_le {R : Set ℝ} {a : ℝ} (ha0 : 0 < a) (hR_meas : MeasurableSet R)
    (hR_sub : R ⊆ Ioo a 1) :
    (∫ x in R, x ^ (-(1 / 2 : ℝ))) ≤ 2 * Real.sqrt (volume.real R) := by
  let s : ℝ := volume.real R
  have hI01_fin : volume (Ioc (0 : ℝ) 1) ≠ ∞ := by simp
  have hR_sub01 : R ⊆ Ioc 0 1 := fun x hx => ⟨ha0.trans (hR_sub hx).1, (hR_sub hx).2.le⟩
  have hs_nn : 0 ≤ s := measureReal_nonneg
  have hs_le1 : s ≤ 1 := by
    have hm := measureReal_mono hR_sub01 hI01_fin
    simpa [s, Real.volume_real_Ioc_of_le zero_le_one] using hm
  rcases hs_nn.eq_or_lt with hs0 | hs_pos
  · have hR_null : volume R = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top_of_subset hR_sub01 hI01_fin)).mp hs0.symm
    have hrest : volume.restrict R = 0 := Measure.restrict_eq_zero.mpr hR_null
    rw [hrest, integral_zero_measure]
    positivity
  · have hR_int : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) R volume := by
      have hIcc : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (Icc a 1) volume := by
        refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
        exact continuousOn_id.rpow_const fun x hx => Or.inl (ha0.trans_le hx.1).ne'
      exact hIcc.mono_set fun x hx => ⟨(hR_sub hx).1.le, (hR_sub hx).2.le⟩
    have hs_int : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (Ioc 0 s) volume := by
      have hii := @intervalIntegral.intervalIntegrable_rpow' 0 s (-(1 / 2 : ℝ)) (by norm_num)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hs_pos.le).mp hii
    have hs_eval : (∫ x in Ioc 0 s, x ^ (-(1 / 2 : ℝ))) = 2 * Real.sqrt s := by
      rw [← intervalIntegral.integral_of_le hs_pos.le, integral_rpow (Or.inl (by norm_num))]
      have hexp : -(1 / 2 : ℝ) + 1 = 1 / 2 := by ring
      rw [hexp, Real.zero_rpow (by norm_num), sub_zero, ← Real.sqrt_eq_rpow]
      ring
    rw [← hs_eval, ← integral_indicator hR_meas, ← integral_indicator measurableSet_Ioc]
    have hcR : Integrable (R.indicator fun _ : ℝ => s ^ (-(1 / 2 : ℝ))) volume :=
      (integrable_indicator_iff hR_meas).mpr
        (integrableOn_const (measure_ne_top_of_subset hR_sub01 hI01_fin))
    have hcS : Integrable ((Ioc 0 s).indicator fun _ : ℝ => s ^ (-(1 / 2 : ℝ))) volume :=
      (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
    have hc_eq : (∫ x : ℝ, R.indicator (fun _ => s ^ (-(1 / 2 : ℝ))) x) =
        ∫ x : ℝ, (Ioc 0 s).indicator (fun _ => s ^ (-(1 / 2 : ℝ))) x := by
      rw [integral_indicator hR_meas, integral_indicator measurableSet_Ioc,
        setIntegral_const, setIntegral_const, Real.volume_real_Ioc_of_le hs_pos.le]
      simp [s]
    have hpt : ∀ x : ℝ,
        R.indicator (fun x => x ^ (-(1 / 2 : ℝ))) x -
          R.indicator (fun _ => s ^ (-(1 / 2 : ℝ))) x ≤
        (Ioc 0 s).indicator (fun x => x ^ (-(1 / 2 : ℝ))) x -
          (Ioc 0 s).indicator (fun _ => s ^ (-(1 / 2 : ℝ))) x := by
      intro x
      by_cases hx0 : x ≤ 0
      · have hxR : x ∉ R := fun h => by linarith [ha0, (hR_sub h).1]
        have hxS : x ∉ Ioc 0 s := fun h => by linarith [h.1]
        simp [hxR, hxS]
      · push Not at hx0
        by_cases hxs : x ≤ s
        · have hxS : x ∈ Ioc 0 s := ⟨hx0, hxs⟩
          have hpow_ge : s ^ (-(1 / 2 : ℝ)) ≤ x ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hx0 hxs (by norm_num)
          have hpow_ge' : s ^ (-(2 : ℝ)⁻¹) ≤ x ^ (-(2 : ℝ)⁻¹) := by
            simpa [one_div] using hpow_ge
          by_cases hxR : x ∈ R <;> simp [hxR, hxS, hpow_ge']
        · push Not at hxs
          have hxS : x ∉ Ioc 0 s := fun h => not_le.mpr hxs h.2
          have hpow_le : x ^ (-(1 / 2 : ℝ)) ≤ s ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hs_pos hxs.le (by norm_num)
          have hpow_le' : x ^ (-(2 : ℝ)⁻¹) ≤ s ^ (-(2 : ℝ)⁻¹) := by
            simpa [one_div] using hpow_le
          by_cases hxR : x ∈ R <;> simp [hxR, hxS, hpow_le']
    have hintR := (integrable_indicator_iff hR_meas).mpr hR_int
    have hintS := (integrable_indicator_iff measurableSet_Ioc).mpr hs_int
    have hint_le :
        (∫ x : ℝ, (R.indicator (fun x => x ^ (-(1 / 2 : ℝ))) x -
          R.indicator (fun _ => s ^ (-(1 / 2 : ℝ))) x)) ≤
        ∫ x : ℝ, ((Ioc 0 s).indicator (fun x => x ^ (-(1 / 2 : ℝ))) x -
          (Ioc 0 s).indicator (fun _ => s ^ (-(1 / 2 : ℝ))) x) :=
      integral_mono (hintR.sub hcR) (hintS.sub hcS) hpt
    rw [integral_sub hintR hcR, integral_sub hintS hcS, hc_eq] at hint_le
    linarith

/-- Quantitative record measure estimate (13.4). -/
theorem recordSet_many (hd : 2 ≤ d) {ε N : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hN : 0 < N) {U : Set (Euc d)} (hU : IsFiniteVolOpen U) {κ : ℝ} (hκ : 0 ≤ κ)
    (hAver : AveragingBound ε N U κ) (hMeans93 : MeansOrderOneBound N U)
    (hMeans81 : MeansCountBound ε N U) (hMeans32 : MeansLossBound N U) :
    ((ε / 8) * H U (predict U N)) / 16 ≤
        64 * H U (predict U N) * ∫ x in recordSet ε N U κ, x ^ (-(1 / 2 : ℝ)) ∧
      64 * H U (predict U N) * (∫ x in recordSet ε N U κ, x ^ (-(1 / 2 : ℝ))) ≤
        128 * H U (predict U N) * Real.sqrt (volume.real (recordSet ε N U κ)) ∧
      ε ^ 2 / 2 ^ 28 ≤ volume.real (recordSet ε N U κ) := by
  have hd1 : 1 ≤ d := by omega
  rcases x0_bounds hε0 hε1 with ⟨hx0_pos, hx0_lt1, _⟩
  let A : ℝ := H U (predict U N)
  have hA : 0 < A := by
    have h1 := (hMeans93 1 ⟨zero_lt_one, le_rfl⟩).1
    dsimp [A]; simpa using h1
  rcases exists_lipschitzOnWith_recordFun hd (ε := ε) hN hU κ hx0_pos hx0_lt1.le with ⟨Cf, hCf⟩
  rcases exists_lipschitzOnWith_runningMax hd hε0 hε1 hN hU hκ hMeans93 hx0_pos hx0_lt1.le with
    ⟨Cm, hCm⟩
  have hac_f : AbsolutelyContinuousOnInterval (recordFun ε N U κ) (x0 ε) 1 :=
    (uIcc_of_le hx0_lt1.le ▸ hCf).absolutelyContinuousOnInterval
  have hac_m : AbsolutelyContinuousOnInterval (runningMax ε N U κ) (x0 ε) 1 :=
    (uIcc_of_le hx0_lt1.le ▸ hCm).absolutelyContinuousOnInterval
  have hftc := hac_m.integral_deriv_eq_sub
  have hm_gap : ((ε / 8) * A) / 16 ≤
      runningMax ε N U κ 1 - runningMax ε N U κ (x0 ε) := by
    have h1 := runningMax_one_ge hd hε0 hε1 hN hU hκ hAver hMeans93
    have h0 := runningMax_x0_le hε0 hε1 hN hU hκ hMeans93
    dsimp [A] at *
    linarith
  let R : Set ℝ := recordSet ε N U κ
  have hR_meas : MeasurableSet R := measurableSet_recordSet ε N U κ
  have hR_sub : R ⊆ Ioo (x0 ε) 1 := recordSet_subset ε N U κ
  have hR_sub_Ioc : R ⊆ Ioc (x0 ε) 1 := fun x hx => ⟨(hR_sub hx).1, (hR_sub hx).2.le⟩
  have hrhs_int_Icc : IntegrableOn (fun x : ℝ => 64 * A * x ^ (-(1 / 2 : ℝ))) (Icc (x0 ε) 1)
      volume := by
    refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
    exact continuousOn_const.mul
      (continuousOn_id.rpow_const fun x hx => Or.inl (hx0_pos.trans_le hx.1).ne')
  have h_ind_int : IntervalIntegrable
      (R.indicator fun x : ℝ => 64 * A * x ^ (-(1 / 2 : ℝ))) volume (x0 ε) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx0_lt1.le]
    have hR_int : IntegrableOn (fun x : ℝ => 64 * A * x ^ (-(1 / 2 : ℝ))) R volume :=
      hrhs_int_Icc.mono_set fun x hx => ⟨(hR_sub hx).1.le, (hR_sub hx).2.le⟩
    exact ((integrable_indicator_iff hR_meas).mpr hR_int).integrableOn
  have hreg_ae : ∀ᵐ x : ℝ ∂volume, x ∈ Ioi (0 : ℝ) → Regular U (predict U (N * x)) := by
    rw [ae_iff]
    simpa [not_imp] using volume_not_regular_predict_eq_zero hd1 hU hN
  have hnot0 : ∀ᵐ x : ℝ ∂volume, x ≠ x0 ε := by simp [ae_iff]
  have hnot1 : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by simp [ae_iff]
  have hae_le : deriv (runningMax ε N U κ) ≤ᵐ[volume.restrict (Icc (x0 ε) 1)]
      R.indicator (fun z : ℝ => 64 * A * z ^ (-(1 / 2 : ℝ))) := by
    change ∀ᵐ x : ℝ ∂volume.restrict (Icc (x0 ε) 1), _
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hac_f.ae_differentiableAt, hac_m.ae_differentiableAt, hreg_ae, hnot0, hnot1]
      with x hdf hdm hreg hne0 hne1 hxIcc0
    have hxIcc : x ∈ uIcc (x0 ε) 1 := by rwa [uIcc_of_le hx0_lt1.le]
    have hxIoo : x ∈ Ioo (x0 ε) 1 := ⟨lt_of_le_of_ne hxIcc0.1 hne0.symm, lt_of_le_of_ne hxIcc0.2 hne1⟩
    have hx0 : 0 < x := hx0_pos.trans hxIoo.1
    have hmono := monotoneOn_runningMax hd1 hε0 hε1 hN hU hκ hMeans93
    have hm'_nn : 0 ≤ deriv (runningMax ε N U κ) x := by
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx0 hxIoo.2)]
      exact hmono.derivWithin_nonneg
    rcases hm'_nn.eq_or_lt with hm'0 | hm'_pos
    · rw [← hm'0]
      by_cases hxR : x ∈ R
      · rw [indicator_of_mem hxR]
        positivity
      · simp [hxR]
    · have hxR : x ∈ R := ⟨hxIoo, hreg hx0, hdf hxIcc, hdm hxIcc, hm'_pos⟩
      rw [indicator_of_mem hxR]
      exact deriv_runningMax_le_on_recordSet hd hε0 hε1 hN hU hκ hMeans93 hMeans81 hMeans32 hxR
  have hint_deriv_le : (∫ x in (x0 ε)..1, deriv (runningMax ε N U κ) x) ≤
      ∫ x in (x0 ε)..1, R.indicator (fun z : ℝ => 64 * A * z ^ (-(1 / 2 : ℝ))) x :=
    intervalIntegral.integral_mono_ae_restrict hx0_lt1.le
      hac_m.intervalIntegrable_deriv h_ind_int hae_le
  have h_ind_eval : (∫ x in (x0 ε)..1,
      R.indicator (fun z : ℝ => 64 * A * z ^ (-(1 / 2 : ℝ))) x) =
      64 * A * ∫ x in R, x ^ (-(1 / 2 : ℝ)) := by
    rw [intervalIntegral.integral_of_le hx0_lt1.le,
      setIntegral_indicator hR_meas, inter_eq_self_of_subset_right hR_sub_Ioc,
      integral_const_mul]
  have hfirst : ((ε / 8) * A) / 16 ≤ 64 * A * ∫ x in R, x ^ (-(1 / 2 : ℝ)) := by
    linarith [hm_gap, hftc, hint_deriv_le, h_ind_eval]
  have hsecond : 64 * A * (∫ x in R, x ^ (-(1 / 2 : ℝ))) ≤
      128 * A * Real.sqrt (volume.real R) := by
    have hbath := setIntegral_inv_sqrt_le hx0_pos hR_meas hR_sub
    nlinarith
  have hthird : ε ^ 2 / 2 ^ 28 ≤ volume.real R := by
    have hcomb : ((ε / 8) * A) / 16 ≤ Real.sqrt (volume.real R) * (128 * A) := by
      linarith [hfirst, hsecond]
    have hsq_ge : ε / 2 ^ 14 ≤ Real.sqrt (volume.real R) := by
      have hdiv : (((ε / 8) * A) / 16) / (128 * A) ≤ Real.sqrt (volume.real R) :=
        (div_le_iff₀ (by positivity)).mpr hcomb
      have heq : (((ε / 8) * A) / 16) / (128 * A) = ε / 2 ^ 14 := by
        field_simp [hA.ne']
        norm_num
      rwa [heq] at hdiv
    have hsq := mul_self_le_mul_self (by positivity) hsq_ge
    rw [Real.mul_self_sqrt measureReal_nonneg] at hsq
    calc ε ^ 2 / 2 ^ 28 = (ε / 2 ^ 14) * (ε / 2 ^ 14) := by ring
      _ ≤ volume.real R := hsq
  exact ⟨hfirst, hsecond, hthird⟩

/-! ## 5. All orders through one: positive `Z`, majorant `J_*`, and (13.5) -/

/-- Positivity of the order-one surplus `Z` on `recordSet`. -/
theorem Z_pos_of_mem_recordSet (hd : 1 ≤ d) {ε N : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hN : 0 < N) {U : Set (Euc d)} (hU : IsFiniteVolOpen U) {κ : ℝ} (hκ : 0 ≤ κ)
    (hMeans93 : MeansOrderOneBound N U) {x : ℝ} (hx : x ∈ recordSet ε N U κ) :
    0 < Z ε U κ (predict U (N * x)) := by
  rcases recordSet_eq_and_pos hd hε0 hε1 hN hU hκ hMeans93 hx with ⟨_, hf_pos, _⟩
  rcases x0_bounds hε0 hε1 with ⟨hx0_pos, _, _⟩
  have hx0 : 0 < x := hx0_pos.trans hx.1.1
  let E : ℝ := predict U (N * x)
  have hE : 0 < E := predict_pos hU (mul_pos hN hx0)
  rw [recordFun_pos_eq hx0] at hf_pos
  have hnum_pos : 0 < H U E - (1 - ε / 8) * G U κ E :=
    (div_pos_iff_of_pos_right (Real.sqrt_pos.mpr hx0)).mp hf_pos
  rw [H_sub_G_eq_Z hd ε U κ hE] at hnum_pos
  have hw : 0 < weylConst 1 d * E ^ ((d : ℝ) / 2 + 1) := by
    have := weylConst_pos zero_le_one d
    positivity
  exact (mul_pos_iff_of_pos_left hw).mp hnum_pos

lemma JStar_self (ε : ℝ) (U : Set (Euc d)) (κ : ℝ) {E : ℝ} (hE : 0 < E) :
    JStar ε U κ E E = H U E := by
  unfold JStar
  rw [div_self hE.ne', Real.one_rpow, one_mul]
  ring

lemma H_le_JStar_of_mem_recordSet (hd : 1 ≤ d) {ε N : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hN : 0 < N) {U : Set (Euc d)} (hU : IsFiniteVolOpen U) {κ : ℝ} (hκ : 0 ≤ κ)
    (hMeans93 : MeansOrderOneBound N U) {x : ℝ} (hx : x ∈ recordSet ε N U κ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (predict U (N * x))) :
    H U t ≤ JStar ε U κ (predict U (N * x)) t := by
  rcases x0_bounds hε0 hε1 with ⟨hx0_pos, _, _⟩
  have hx0 : 0 < x := hx0_pos.trans hx.1.1
  have hx1 : x < 1 := hx.1.2
  let E : ℝ := predict U (N * x)
  have hE : 0 < E := predict_pos hU (mul_pos hN hx0)
  rcases ht.1.eq_or_lt with rfl | htpos
  · have hH0 : H U 0 = 0 := by
      unfold H
      rw [Real.zero_rpow (by positivity), mul_zero, zero_mul]
    have hJ0 : JStar ε U κ E 0 = 0 := by
      unfold JStar G
      have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
      rw [Real.zero_rpow (by positivity), mul_zero, mul_zero, zero_div,
        Real.zero_rpow (by linarith), zero_mul, add_zero]
    rw [hH0, hJ0]
  · let y : ℝ := x * (t / E) ^ ((d : ℝ) / 2)
    have hy0 : 0 < y := by
      dsimp [y]
      have := Real.rpow_pos_of_pos (div_pos htpos hE) ((d : ℝ) / 2)
      positivity
    have hyx : y ≤ x := by
      dsimp [y]
      have hr1 : (t / E) ^ ((d : ℝ) / 2) ≤ 1 :=
        Real.rpow_le_one (div_nonneg htpos.le hE.le) ((div_le_one hE).mpr ht.2) (by positivity)
      exact mul_le_of_le_one_right hx0.le hr1
    have hpred_y : predict U (N * y) = t := by
      have hNy : N * y = (N * x) * (t / E) ^ ((d : ℝ) / 2) := by dsimp [y]; ring
      rw [hNy, predict_mul hU (mul_nonneg hN.le hx0.le)
        (Real.rpow_nonneg (div_nonneg htpos.le hE.le) _)]
      change E * ((t / E) ^ ((d : ℝ) / 2)) ^ ((2 : ℝ) / d) = t
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      rw [← Real.rpow_mul (div_nonneg htpos.le hE.le),
        show ((d : ℝ) / 2) * ((2 : ℝ) / d) = 1 by field_simp, Real.rpow_one,
        mul_div_cancel₀ _ hE.ne']
    have hsqy : Real.sqrt y = Real.sqrt x * (t / E) ^ ((d : ℝ) / 4) := by
      dsimp [y]
      rw [Real.sqrt_mul hx0.le, Real.sqrt_eq_rpow ((t / E) ^ ((d : ℝ) / 2)),
        ← Real.rpow_mul (div_nonneg htpos.le hE.le)]
      congr 2; ring
    rcases recordSet_eq_and_pos hd hε0 hε1 hN hU hκ hMeans93 hx with ⟨hmf, _, _⟩
    have hfy_le : recordFun ε N U κ y ≤ recordFun ε N U κ x := by
      rw [← hmf]
      exact le_runningMax hd hε0 hε1 hN hU hκ hMeans93 hy0.le hyx hx1.le
    rw [recordFun_pos_eq hy0, recordFun_pos_eq hx0, hpred_y] at hfy_le
    have hsqy_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
    have hsqx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    have hmul := (div_le_iff₀ hsqy_pos).mp hfy_le
    rw [hsqy] at hmul
    have hrhs : (H U E - (1 - ε / 8) * G U κ E) / Real.sqrt x *
        (Real.sqrt x * (t / E) ^ ((d : ℝ) / 4)) =
        (t / E) ^ ((d : ℝ) / 4) * (H U E - (1 - ε / 8) * G U κ E) := by
      field_simp [hsqx_pos.ne']
    rw [hrhs] at hmul
    unfold JStar
    linarith

/-- Explicit derivative formula for `J_*(t)` on `t > 0`. -/
def JStarDeriv (ε : ℝ) (U : Set (Euc d)) (κ E t : ℝ) : ℝ :=
  (1 - ε / 8) * weylConst 0 d * surfaceRatio 0 d * scaledPerim U κ *
      t ^ ((d : ℝ) / 2 - 1 / 2) +
    ((d : ℝ) / 4) * (E ^ ((d : ℝ) / 4))⁻¹ * (H U E - (1 - ε / 8) * G U κ E) *
      t ^ ((d : ℝ) / 4 - 1)

lemma hasDerivAt_JStar (ε : ℝ) (U : Set (Euc d)) (κ : ℝ) {E t : ℝ} (hE : 0 < E) (ht : 0 < t) :
    HasDerivAt (JStar ε U κ E) (JStarDeriv ε U κ E t) t := by
  have hev : JStar ε U κ E =ᶠ[𝓝 t] fun z : ℝ =>
      ((1 - ε / 8) *
        (weylConst 0 d * surfaceRatio 0 d * scaledPerim U κ / ((d : ℝ) / 2 + 1 / 2))) *
        z ^ ((d : ℝ) / 2 + 1 / 2) +
      ((E ^ ((d : ℝ) / 4))⁻¹ * (H U E - (1 - ε / 8) * G U κ E)) * z ^ ((d : ℝ) / 4) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with z hz
    unfold JStar G
    rw [Real.div_rpow (mem_Ioi.mp hz).le hE.le]
    ring
  have hd1 := (Real.hasDerivAt_rpow_const (x := t) (p := (d : ℝ) / 2 + 1 / 2)
    (Or.inl ht.ne')).const_mul
    ((1 - ε / 8) * (weylConst 0 d * surfaceRatio 0 d * scaledPerim U κ / ((d : ℝ) / 2 + 1 / 2)))
  have hd2 := (Real.hasDerivAt_rpow_const (x := t) (p := (d : ℝ) / 4)
    (Or.inl ht.ne')).const_mul
    ((E ^ ((d : ℝ) / 4))⁻¹ * (H U E - (1 - ε / 8) * G U κ E))
  have hd_sum := (hd1.add hd2).congr_of_eventuallyEq hev
  convert hd_sum using 1
  unfold JStarDeriv
  have hrho : (0 : ℝ) < (d : ℝ) / 2 + 1 / 2 := by positivity
  have hexp : (d : ℝ) / 2 + 1 / 2 - 1 = (d : ℝ) / 2 - 1 / 2 := by ring
  rw [hexp]
  field_simp [hrho.ne']

lemma exists_lipschitzOnWith_of_hasDerivAt_continuousOn {f f' : ℝ → ℝ} {a b : ℝ}
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hcont : ContinuousOn f' (Icc a b)) :
    ∃ C : ℝ≥0, LipschitzOnWith C f (Icc a b) := by
  rcases isCompact_Icc.exists_bound_of_continuousOn hcont with ⟨M, hM⟩
  let L : ℝ := max M 0
  have hL : 0 ≤ L := le_max_right M 0
  have hbound : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → |f y - f x| ≤ L * (y - x) := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | _
    · simp
    · have hmvt := (convex_Icc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := f) (C := L)
        (fun t (ht : t ∈ Icc x y) =>
          (hderiv t ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩).hasDerivWithinAt)
        (fun t (ht : t ∈ Icc x y) =>
          (hM t ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩).trans (le_max_left M 0))
        (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy)
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] using hmvt
  refine exists_lipschitzOnWith_of_abs_sub hL fun x hx y hy => ?_
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (f x), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hbound x hx y hy hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hbound y hy x hx hyx

lemma continuousOn_JStarDeriv (ε : ℝ) (U : Set (Euc d)) (κ E : ℝ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (JStarDeriv ε U κ E) (Icc a b) := by
  unfold JStarDeriv
  refine (continuousOn_const.mul ?_).add (continuousOn_const.mul ?_)
  · exact continuousOn_id.rpow_const fun t ht => Or.inl (ha.trans_le ht.1).ne'
  · exact continuousOn_id.rpow_const fun t ht => Or.inl (ha.trans_le ht.1).ne'

/-- Estimate (13.5) at order `σ = 0` on `recordSet`. -/
lemma deficit_zero_ge_on_recordSet (hd : 2 ≤ d) {ε N : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hN : 0 < N) {U : Set (Euc d)} (hU : IsFiniteVolOpen U) {κ : ℝ} (hκ : 0 ≤ κ)
    (hMeans93 : MeansOrderOneBound N U) {x : ℝ} (hx : x ∈ recordSet ε N U κ) :
    (1 - ε / 8) * surfaceRatio 0 d * scaledPerim U κ / Real.sqrt (predict U (N * x)) +
      Z ε U κ (predict U (N * x)) / 4 ≤ deficit U 0 (predict U (N * x)) := by
  have hd1 : 1 ≤ d := by omega
  rcases x0_bounds hε0 hε1 with ⟨hx0_pos, _, _⟩
  have hx0 : 0 < x := hx0_pos.trans hx.1.1
  let E : ℝ := predict U (N * x)
  have hE : 0 < E := predict_pos hU (mul_pos hN hx0)
  have hreg : Regular U E := hx.2.1
  have hZ_pos : 0 < Z ε U κ E := Z_pos_of_mem_recordSet hd1 hε0 hε1 hN hU hκ hMeans93 hx
  have hdH := hasDerivAt_H hd1 hU hE hreg
  have hdJ := hasDerivAt_JStar ε U κ hE hE
  let y : ℕ → ℝ := fun n => E - E / ((n : ℝ) + 2)
  have hy_mem : ∀ n : ℕ, y n ∈ Ioo 0 E := fun n => by
    dsimp [y]
    have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv : E / ((n : ℝ) + 2) < E := div_lt_self hE hn
    have hdiv_pos : 0 < E / ((n : ℝ) + 2) := by positivity
    exact ⟨by linarith, by linarith⟩
  have hy_tend : Tendsto y atTop (𝓝[≠] E) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n => (hy_mem n).2.ne⟩
    have hdiv0 : Tendsto (fun n : ℕ => E / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have ht1 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa using tendsto_const_nhds.div_atTop ht1
    simpa using tendsto_const_nhds.sub hdiv0
  have hslope_le : ∀ n : ℕ,
      (slope (JStar ε U κ E) E ∘ y) n ≤ (slope (H U) E ∘ y) n := fun n => by
    have hyn := hy_mem n
    have hle := H_le_JStar_of_mem_recordSet hd1 hε0 hε1 hN hU hκ hMeans93 hx ⟨hyn.1.le, hyn.2.le⟩
    have hself := JStar_self ε U κ hE
    simp only [slope_def_field, Function.comp_apply]
    rw [hself]
    have hneg : y n - E < 0 := by linarith [hyn.2]
    exact div_le_div_of_nonpos_of_le hneg.le (by linarith)
  have hJ_le_H : JStarDeriv ε U κ E E ≤ weylConst 0 d * E ^ ((d : ℝ) / 2) * deficit U 0 E :=
    le_of_tendsto_of_tendsto
      ((hasDerivAt_iff_tendsto_slope.mp hdJ).comp hy_tend)
      ((hasDerivAt_iff_tendsto_slope.mp hdH).comp hy_tend)
      (Eventually.of_forall hslope_le)
  have hJ_eval : JStarDeriv ε U κ E E =
      weylConst 0 d * E ^ ((d : ℝ) / 2) *
        ((1 - ε / 8) * surfaceRatio 0 d * scaledPerim U κ / Real.sqrt E +
          (((d : ℝ) / 2) / (2 * ((d : ℝ) / 2 + 1))) * Z ε U κ E) := by
    unfold JStarDeriv
    rw [H_sub_G_eq_Z hd1 ε U κ hE, weylConst_zero_eq_mul_one d]
    have hpow1 : E ^ ((d : ℝ) / 2 - 1 / 2) = E ^ ((d : ℝ) / 2) / Real.sqrt E := by
      rw [Real.sqrt_eq_rpow, Real.rpow_sub hE]
    have hpow2 : (E ^ ((d : ℝ) / 4))⁻¹ * E ^ ((d : ℝ) / 2 + 1) * E ^ ((d : ℝ) / 4 - 1) =
        E ^ ((d : ℝ) / 2) := by
      rw [Real.rpow_add_one hE.ne', Real.rpow_sub hE, Real.rpow_one]
      have hE4 : 0 < E ^ ((d : ℝ) / 4) := Real.rpow_pos_of_pos hE _
      field_simp [hE.ne', hE4.ne']
    rw [hpow1]
    have hrearr : ((d : ℝ) / 4) * (E ^ ((d : ℝ) / 4))⁻¹ *
        (weylConst 1 d * E ^ ((d : ℝ) / 2 + 1) * Z ε U κ E) * E ^ ((d : ℝ) / 4 - 1) =
        ((d : ℝ) / 4) * weylConst 1 d * Z ε U κ E *
          ((E ^ ((d : ℝ) / 4))⁻¹ * E ^ ((d : ℝ) / 2 + 1) * E ^ ((d : ℝ) / 4 - 1)) := by ring
    rw [hrearr, hpow2]
    have hnu1 : (0 : ℝ) < (d : ℝ) / 2 + 1 := by positivity
    have hsqE : 0 < Real.sqrt E := Real.sqrt_pos.mpr hE
    field_simp [hnu1.ne', hsqE.ne']
    ring
  rw [hJ_eval] at hJ_le_H
  have hw0 : 0 < weylConst 0 d * E ^ ((d : ℝ) / 2) := by
    have := weylConst_pos le_rfl d
    positivity
  have hdiv_le : (1 - ε / 8) * surfaceRatio 0 d * scaledPerim U κ / Real.sqrt E +
      (((d : ℝ) / 2) / (2 * ((d : ℝ) / 2 + 1))) * Z ε U κ E ≤ deficit U 0 E :=
    le_of_mul_le_mul_left hJ_le_H hw0
  have hquarter : 1 / 4 ≤ ((d : ℝ) / 2) / (2 * ((d : ℝ) / 2 + 1)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  nlinarith

/-- Estimate (13.5) at positive orders `0 < σ < 1` on `recordSet`, via integration by parts
against `σ (E - t)^{σ - 1}`, the scaled Beta integral, and Gamma log-convexity. -/
lemma deficit_Ioo_ge_on_recordSet (hd : 2 ≤ d) {ε N : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hN : 0 < N) {U : Set (Euc d)} (hU : IsFiniteVolOpen U) {κ : ℝ} (hκ : 0 ≤ κ)
    (hMeans93 : MeansOrderOneBound N U) {x : ℝ} (hx : x ∈ recordSet ε N U κ)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    (1 - ε / 8) * surfaceRatio σ d * scaledPerim U κ / Real.sqrt (predict U (N * x)) +
      Z ε U κ (predict U (N * x)) / 4 ≤ deficit U σ (predict U (N * x)) := by
  have hd1 : 1 ≤ d := by omega
  rcases x0_bounds hε0 hε1 with ⟨hx0_pos, _, _⟩
  have hx0 : 0 < x := hx0_pos.trans hx.1.1
  let E : ℝ := predict U (N * x)
  have hE : 0 < E := predict_pos hU (mul_pos hN hx0)
  have hZ_pos : 0 < Z ε U κ E := Z_pos_of_mem_recordSet hd1 hε0 hε1 hN hU hκ hMeans93 hx
  -- Step 1: Lipschitz bound `D(E - δ) ≤ LD * δ` near `E`, where `D(t) = J_*(t) - H(t) ≥ 0`.
  let D : ℝ → ℝ := fun t => JStar ε U κ E t - H U t
  have hD_nn : ∀ t ∈ Icc (0 : ℝ) E, 0 ≤ D t := fun t ht =>
    sub_nonneg.mpr (H_le_JStar_of_mem_recordSet hd1 hε0 hε1 hN hU hκ hMeans93 hx ht)
  have hDE : D E = 0 := by dsimp [D]; rw [JStar_self ε U κ hE, sub_self]
  rcases exists_lipschitzOnWith_of_hasDerivAt_continuousOn (a := E / 2) (b := E)
    (fun t ht => hasDerivAt_JStar ε U κ hE (by linarith [ht.1]))
    (continuousOn_JStarDeriv ε U κ E (by positivity)) with ⟨CJ_top, hCJ_top⟩
  rcases exists_lipschitzOnWith_H hd1 hU hE.le with ⟨CH_top, hCH_top⟩
  let LD : ℝ := (CJ_top : ℝ) + (CH_top : ℝ)
  have hLD_nn : 0 ≤ LD := by dsimp [LD]; positivity
  have hD_lip_top : ∀ δ : ℝ, 0 < δ → δ ≤ E / 2 → D (E - δ) ≤ LD * δ := by
    intro δ hδ0 hδE
    have hmem : E - δ ∈ Icc (E / 2) E := ⟨by linarith, by linarith⟩
    have hmem0 : E - δ ∈ Icc 0 E := ⟨by linarith, by linarith⟩
    have h1 := (lipschitzOnWith_iff_dist_le_mul.mp hCJ_top) (E - δ) hmem E ⟨by linarith, le_rfl⟩
    have h2 := (lipschitzOnWith_iff_dist_le_mul.mp hCH_top) (E - δ) hmem0 E ⟨hE.le, le_rfl⟩
    simp only [Real.dist_eq, show E - δ - E = -δ by ring, abs_neg, abs_of_pos hδ0] at h1 h2
    have habs : |D (E - δ) - D E| ≤ LD * δ := by
      calc |D (E - δ) - D E|
          = |(JStar ε U κ E (E - δ) - JStar ε U κ E E) - (H U (E - δ) - H U E)| := by
              dsimp [D]; ring_nf
        _ ≤ |JStar ε U κ E (E - δ) - JStar ε U κ E E| + |H U (E - δ) - H U E| := abs_sub _ _
        _ ≤ LD * δ := by dsimp [LD]; linarith
    rw [hDE, sub_zero, abs_of_nonneg (hD_nn (E - δ) hmem0)] at habs
    exact habs
  -- Step 2: Integrability of `J_*'(t) (E - t)^{σ - 1}` and `(J_*'(t) - H'(t)) (E - t)^{σ - 1}`.
  let c1 : ℝ := (1 - ε / 8) * weylConst 0 d * surfaceRatio 0 d * scaledPerim U κ
  let c2 : ℝ := ((d : ℝ) / 4) * (E ^ ((d : ℝ) / 4))⁻¹ * (H U E - (1 - ε / 8) * G U κ E)
  have hJ1_int : IntervalIntegrable
      (fun t : ℝ => c1 * (t ^ (((d : ℝ) / 2 + 1 / 2) - 1) * (E - t) ^ (σ - 1))) volume 0 E :=
    (intervalIntegrable_beta_scaled (by positivity) hσ0 hE).const_mul c1
  have hd4_pos : (0 : ℝ) < (d : ℝ) / 4 := by
    have h : (0 : ℝ) < d := by exact_mod_cast hd1
    linarith
  have hJ2_int : IntervalIntegrable
      (fun t : ℝ => c2 * (t ^ ((d : ℝ) / 4 - 1) * (E - t) ^ (σ - 1))) volume 0 E :=
    (intervalIntegrable_beta_scaled hd4_pos hσ0 hE).const_mul c2
  have hJ_int : IntervalIntegrable
      (fun t : ℝ => JStarDeriv ε U κ E t * (E - t) ^ (σ - 1)) volume 0 E := by
    refine (hJ1_int.add hJ2_int).congr fun t _ => ?_
    unfold JStarDeriv
    have hexp : (d : ℝ) / 2 + 1 / 2 - 1 = (d : ℝ) / 2 - 1 / 2 := by ring
    dsimp [c1, c2]
    rw [hexp]
    ring
  rcases deficit_mul_eq_integral_deriv_H hd1 hU hσ0 hE with ⟨hH_int, hH_val⟩
  let F : ℝ → ℝ := fun t =>
    JStarDeriv ε U κ E t * (E - t) ^ (σ - 1) - deriv (H U) t * (E - t) ^ (σ - 1)
  have hF_int : IntervalIntegrable F volume 0 E := hJ_int.sub hH_int
  -- Step 3: Integration by parts on `[δ, E - δ]` for `0 < δ < E / 3`.
  have hibp_bound : ∀ δ : ℝ, 0 < δ → δ < E / 3 →
      (∫ t in δ..(E - δ), F t) ≤ LD * δ ^ σ := by
    intro δ hδ0 hδ3
    have hδ_le : δ ≤ E - δ := by linarith
    rcases exists_lipschitzOnWith_of_hasDerivAt_continuousOn (a := δ) (b := E - δ)
      (fun t ht => hasDerivAt_JStar ε U κ hE (hδ0.trans_le ht.1))
      (continuousOn_JStarDeriv ε U κ E hδ0) with ⟨CJ_mid, hCJ_mid⟩
    have hac_J : AbsolutelyContinuousOnInterval (JStar ε U κ E) δ (E - δ) :=
      (uIcc_of_le hδ_le ▸ hCJ_mid).absolutelyContinuousOnInterval
    have hac_H : AbsolutelyContinuousOnInterval (H U) δ (E - δ) :=
      absolutelyContinuousOnInterval_H hd1 hU hδ0.le hδ_le
    have hac_D : AbsolutelyContinuousOnInterval D δ (E - δ) := hac_J.fun_sub hac_H
    let w : ℝ → ℝ := fun t => (E - t) ^ (σ - 1)
    let w' : ℝ → ℝ := fun t => (1 - σ) * (E - t) ^ (σ - 2)
    have hderiv_w : ∀ t ∈ Icc δ (E - δ), HasDerivAt w (w' t) t := by
      intro t ht
      have hEt : 0 < E - t := by linarith [ht.2]
      have hr := (Real.hasDerivAt_rpow_const (x := E - t) (p := σ - 1) (Or.inl hEt.ne')).comp t
        ((hasDerivAt_const t E).sub (hasDerivAt_id t))
      convert hr using 1
      · rfl
      · have hexp : σ - 1 - 1 = σ - 2 := by ring
        rw [hexp]
        ring
    have hcont_w' : ContinuousOn w' (Icc δ (E - δ)) := by
      dsimp [w']
      refine continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const ?_)
      intro t ht
      exact Or.inl (by change E - t ≠ 0; linarith [ht.2])
    rcases exists_lipschitzOnWith_of_hasDerivAt_continuousOn hderiv_w hcont_w' with
      ⟨Cw, hCw⟩
    have hac_w : AbsolutelyContinuousOnInterval w δ (E - δ) :=
      (uIcc_of_le hδ_le ▸ hCw).absolutelyContinuousOnInterval
    have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hac_w hac_D
    have hF_ae : ∀ᵐ t : ℝ ∂volume, t ∈ uIoc δ (E - δ) → F t = w t * deriv D t := by
      have hreg_ae : ∀ᵐ t : ℝ ∂volume, Regular U t := by
        rw [ae_iff]; exact volume_not_regular_eq_zero U
      filter_upwards [hreg_ae] with t hreg ht
      rw [uIoc_of_le hδ_le] at ht
      have ht0 : 0 < t := hδ0.trans ht.1
      have hdJ_t := hasDerivAt_JStar ε U κ hE ht0
      have hdH_t := hasDerivAt_H hd1 hU ht0 hreg
      have hdD_t : deriv D t = JStarDeriv ε U κ E t - deriv (H U) t := by
        have hsub_d := (hdJ_t.sub hdH_t).deriv
        change deriv D t = _ at hsub_d
        rw [← hdH_t.deriv] at hsub_d
        exact hsub_d
      dsimp [F, w]
      rw [hdD_t]
      ring
    rw [intervalIntegral.integral_congr_ae hF_ae, hibp]
    have hrem_nn : 0 ≤ ∫ t in δ..(E - δ), deriv w t * D t := by
      refine intervalIntegral.integral_nonneg hδ_le fun t ht => ?_
      rw [(hderiv_w t ht).deriv]
      have hEt : 0 < E - t := by linarith [ht.2]
      have hw'_nn : 0 ≤ w' t := by
        dsimp [w']
        have := Real.rpow_pos_of_pos hEt (σ - 2)
        have : 0 < 1 - σ := by linarith
        positivity
      exact mul_nonneg hw'_nn (hD_nn t ⟨hδ0.le.trans ht.1, ht.2.trans (by linarith)⟩)
    have hleft_nn : 0 ≤ w δ * D δ := by
      dsimp [w]
      have hEδ : 0 < E - δ := by linarith
      exact mul_nonneg (Real.rpow_nonneg hEδ.le _) (hD_nn δ ⟨hδ0.le, by linarith⟩)
    have hright_le : w (E - δ) * D (E - δ) ≤ LD * δ ^ σ := by
      dsimp [w]
      rw [sub_sub_cancel]
      have hw_pos : 0 ≤ δ ^ (σ - 1) := Real.rpow_nonneg hδ0.le _
      calc δ ^ (σ - 1) * D (E - δ)
          ≤ δ ^ (σ - 1) * (LD * δ) :=
            mul_le_mul_of_nonneg_left (hD_lip_top δ hδ0 (by linarith)) hw_pos
        _ = LD * (δ ^ (σ - 1) * δ) := by ring
        _ = LD * δ ^ σ := by rw [← Real.rpow_add_one hδ0.ne', sub_add_cancel]
    linarith
  -- Step 4: Let `δ_n = E / (n + 4) → 0` and use continuity of the indefinite integral of `F`.
  have hint_F_nonpos : (∫ t in (0 : ℝ)..E, F t) ≤ 0 := by
    let P : ℝ → ℝ := fun u => ∫ t in (0 : ℝ)..u, F t
    have hP_cont : ContinuousOn P (Icc 0 E) := by
      have hacP := hF_int.absolutelyContinuousOnInterval_intervalIntegral (c := 0)
        (by rw [uIcc_of_le hE.le]; exact ⟨le_rfl, hE.le⟩)
      simpa [uIcc_of_le hE.le] using hacP.continuousOn
    let δseq : ℕ → ℝ := fun n => E / ((n : ℝ) + 4)
    have hδ_pos : ∀ n : ℕ, 0 < δseq n := fun n => by
      dsimp [δseq]
      have : (0 : ℝ) < (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      positivity
    have hδ_lt3 : ∀ n : ℕ, δseq n < E / 3 := fun n => by
      dsimp [δseq]
      have hn : (3 : ℝ) < (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact div_lt_div_of_pos_left hE (by norm_num) hn
    have hδ_tend0 : Tendsto δseq atTop (𝓝 0) := by
      dsimp [δseq]
      have ht1 : Tendsto (fun n : ℕ => (n : ℝ) + 4) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa using tendsto_const_nhds.div_atTop ht1
    have hδ_mem : ∀ n : ℕ, δseq n ∈ Icc 0 E := fun n =>
      ⟨(hδ_pos n).le, (hδ_lt3 n).le.trans (by linarith)⟩
    have hEδ_mem : ∀ n : ℕ, E - δseq n ∈ Icc 0 E := fun n =>
      ⟨by linarith [hδ_lt3 n], by linarith [hδ_pos n]⟩
    have hP_left : Tendsto (fun n : ℕ => P (δseq n)) atTop (𝓝 (P 0)) :=
      (hP_cont 0 ⟨le_rfl, hE.le⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hδ_tend0
          (Eventually.of_forall hδ_mem))
    have hEδ_tendE : Tendsto (fun n : ℕ => E - δseq n) atTop (𝓝 E) := by
      simpa using tendsto_const_nhds.sub hδ_tend0
    have hP_right : Tendsto (fun n : ℕ => P (E - δseq n)) atTop (𝓝 (P E)) :=
      (hP_cont E ⟨hE.le, le_rfl⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hEδ_tendE
          (Eventually.of_forall hEδ_mem))
    have hP_diff_tend : Tendsto (fun n : ℕ => P (E - δseq n) - P (δseq n)) atTop
        (𝓝 (∫ t in (0 : ℝ)..E, F t)) := by
      have hP0 : P 0 = 0 := by simp [P]
      simpa [P, hP0] using hP_right.sub hP_left
    have hP_diff_eq : ∀ n : ℕ, P (E - δseq n) - P (δseq n) =
        ∫ t in (δseq n)..(E - δseq n), F t := by
      intro n
      have h1 : IntervalIntegrable F volume 0 (δseq n) :=
        hF_int.mono_set (by
          rw [uIcc_of_le (hδ_mem n).1, uIcc_of_le hE.le]
          exact Icc_subset_Icc le_rfl (hδ_mem n).2)
      have h2 : IntervalIntegrable F volume (δseq n) (E - δseq n) :=
        hF_int.mono_set (by
          have hle : δseq n ≤ E - δseq n := by linarith [hδ_lt3 n]
          rw [uIcc_of_le hle, uIcc_of_le hE.le]
          exact Icc_subset_Icc (hδ_mem n).1 (hEδ_mem n).2)
      have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
      dsimp [P]
      linarith
    have hrhs_tend0 : Tendsto (fun n : ℕ => LD * (δseq n) ^ σ) atTop (𝓝 0) := by
      have hrpow_tend : Tendsto (fun n : ℕ => (δseq n) ^ σ) atTop (𝓝 ((0 : ℝ) ^ σ)) :=
        (Real.continuousAt_rpow_const 0 σ (Or.inr hσ0.le)).tendsto.comp hδ_tend0
      rw [Real.zero_rpow hσ0.ne'] at hrpow_tend
      simpa using hrpow_tend.const_mul LD
    exact le_of_tendsto_of_tendsto hP_diff_tend hrhs_tend0 (Eventually.of_forall fun n => by
      dsimp only
      rw [hP_diff_eq n]
      exact hibp_bound (δseq n) (hδ_pos n) (hδ_lt3 n))
  -- Step 5: Evaluate the Beta integrals of `J_*'(t)` and conclude (13.5).
  have hJ_le_H : σ * (∫ t in (0 : ℝ)..E, JStarDeriv ε U κ E t * (E - t) ^ (σ - 1)) ≤
      weylConst σ d * E ^ ((d : ℝ) / 2 + σ) * deficit U σ E := by
    rw [hH_val]
    have hsub := intervalIntegral.integral_sub hJ_int hH_int
    change (∫ t in (0 : ℝ)..E, F t) = _ at hsub
    nlinarith [hint_F_nonpos, hsub]
  have hJ_split : (∫ t in (0 : ℝ)..E, JStarDeriv ε U κ E t * (E - t) ^ (σ - 1)) =
      c1 * (∫ t in (0 : ℝ)..E, t ^ (((d : ℝ) / 2 + 1 / 2) - 1) * (E - t) ^ (σ - 1)) +
        c2 * (∫ t in (0 : ℝ)..E, t ^ ((d : ℝ) / 4 - 1) * (E - t) ^ (σ - 1)) := by
    have heq : (fun t : ℝ => JStarDeriv ε U κ E t * (E - t) ^ (σ - 1)) =
        fun t : ℝ => c1 * (t ^ (((d : ℝ) / 2 + 1 / 2) - 1) * (E - t) ^ (σ - 1)) +
          c2 * (t ^ ((d : ℝ) / 4 - 1) * (E - t) ^ (σ - 1)) := by
      ext t
      unfold JStarDeriv
      have hexp : (d : ℝ) / 2 + 1 / 2 - 1 = (d : ℝ) / 2 - 1 / 2 := by ring
      dsimp [c1, c2]
      rw [hexp]
      ring
    rw [heq, intervalIntegral.integral_add hJ1_int hJ2_int,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hterm1_eval : σ * (c1 *
      (∫ t in (0 : ℝ)..E, t ^ (((d : ℝ) / 2 + 1 / 2) - 1) * (E - t) ^ (σ - 1))) =
      weylConst σ d * E ^ ((d : ℝ) / 2 + σ) *
        ((1 - ε / 8) * surfaceRatio σ d * scaledPerim U κ / Real.sqrt E) := by
    rw [integral_beta_scaled (by positivity) hσ0 hE]
    dsimp [c1]
    unfold surfaceRatio
    have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simp [Nat.cast_sub hd1]
    have hw0 : weylConst 0 d ≠ 0 := (weylConst_pos le_rfl d).ne'
    have hws : weylConst σ d ≠ 0 := (weylConst_pos hσ0.le d).ne'
    have hpow : E ^ ((d : ℝ) / 2 + 1 / 2 + σ - 1) = E ^ ((d : ℝ) / 2 + σ) / Real.sqrt E := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hE]
      congr 1; ring
    rw [hpow]
    have hw_rel : σ * weylConst 0 (d - 1) *
        (Real.Gamma ((d : ℝ) / 2 + 1 / 2) * Real.Gamma σ /
          Real.Gamma ((d : ℝ) / 2 + 1 / 2 + σ)) = weylConst σ (d - 1) := by
      unfold weylConst
      rw [hd_sub]
      have h1 : (1 : ℝ) + 0 = 1 := by ring
      have h2 : (1 : ℝ) + ((d : ℝ) - 1) / 2 = (d : ℝ) / 2 + 1 / 2 := by ring
      have h3 : (1 : ℝ) + σ + ((d : ℝ) - 1) / 2 = (d : ℝ) / 2 + 1 / 2 + σ := by ring
      have hGs : Real.Gamma (1 + σ) = σ * Real.Gamma σ := by
        rw [add_comm, Real.Gamma_add_one hσ0.ne']
      rw [h1, h2, h3, Real.Gamma_one, hGs]
      have hG1 : 0 < Real.Gamma ((d : ℝ) / 2 + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
      have hG2 : 0 < Real.Gamma ((d : ℝ) / 2 + 1 / 2 + σ) :=
        Real.Gamma_pos_of_pos (by positivity)
      have hpi : 0 < (4 * Real.pi) ^ (((d : ℝ) - 1) / 2) := Real.rpow_pos_of_pos (by positivity) _
      field_simp
    have hsqE : Real.sqrt E ≠ 0 := (Real.sqrt_pos.mpr hE).ne'
    calc σ * ((1 - ε / 8) * weylConst 0 d * (weylConst 0 (d - 1) / (4 * weylConst 0 d)) *
          scaledPerim U κ *
          (E ^ ((d : ℝ) / 2 + σ) / Real.sqrt E *
            (Real.Gamma ((d : ℝ) / 2 + 1 / 2) * Real.Gamma σ /
              Real.Gamma ((d : ℝ) / 2 + 1 / 2 + σ))))
        = (1 - ε / 8) * scaledPerim U κ * (E ^ ((d : ℝ) / 2 + σ) / Real.sqrt E) / 4 *
            (σ * weylConst 0 (d - 1) *
              (Real.Gamma ((d : ℝ) / 2 + 1 / 2) * Real.Gamma σ /
                Real.Gamma ((d : ℝ) / 2 + 1 / 2 + σ))) := by
          field_simp [hw0]
      _ = (1 - ε / 8) * scaledPerim U κ * (E ^ ((d : ℝ) / 2 + σ) / Real.sqrt E) / 4 *
            weylConst σ (d - 1) := by rw [hw_rel]
      _ = weylConst σ d * E ^ ((d : ℝ) / 2 + σ) *
            ((1 - ε / 8) * (weylConst σ (d - 1) / (4 * weylConst σ d)) *
              scaledPerim U κ / Real.sqrt E) := by
          field_simp [hws, hsqE]
  have hterm2_eval : σ * (c2 *
      (∫ t in (0 : ℝ)..E, t ^ ((d : ℝ) / 4 - 1) * (E - t) ^ (σ - 1))) =
      weylConst σ d * E ^ ((d : ℝ) / 2 + σ) *
        (((Real.Gamma (1 + (d : ℝ) / 4) * Real.Gamma ((d : ℝ) / 2 + 1 + σ)) /
          (Real.Gamma ((d : ℝ) / 4 + σ) * Real.Gamma ((d : ℝ) / 2 + 2))) *
          Z ε U κ E) := by
    have hd4 : 0 < (d : ℝ) / 4 := by
      have : (0 : ℝ) < d := by exact_mod_cast hd1
      positivity
    rw [integral_beta_scaled hd4 hσ0 hE]
    dsimp [c2]
    rw [H_sub_G_eq_Z hd1 ε U κ hE]
    have hpow : (E ^ ((d : ℝ) / 4))⁻¹ * E ^ ((d : ℝ) / 2 + 1) * E ^ ((d : ℝ) / 4 + σ - 1) =
        E ^ ((d : ℝ) / 2 + σ) := by
      have hmulE : E ^ ((d : ℝ) / 2 + 1) * E ^ ((d : ℝ) / 4 + σ - 1) =
          E ^ ((d : ℝ) / 4) * E ^ ((d : ℝ) / 2 + σ) := by
        rw [← Real.rpow_add hE, ← Real.rpow_add hE]
        congr 1; ring
      have hE4 : (E ^ ((d : ℝ) / 4)) ≠ 0 := (Real.rpow_pos_of_pos hE _).ne'
      calc (E ^ ((d : ℝ) / 4))⁻¹ * E ^ ((d : ℝ) / 2 + 1) * E ^ ((d : ℝ) / 4 + σ - 1)
          = (E ^ ((d : ℝ) / 4))⁻¹ * (E ^ ((d : ℝ) / 2 + 1) * E ^ ((d : ℝ) / 4 + σ - 1)) := by
              ring
        _ = (E ^ ((d : ℝ) / 4))⁻¹ * (E ^ ((d : ℝ) / 4) * E ^ ((d : ℝ) / 2 + σ)) := by rw [hmulE]
        _ = E ^ ((d : ℝ) / 2 + σ) := inv_mul_cancel_left₀ hE4 _
    have hGd4 : Real.Gamma (1 + (d : ℝ) / 4) = ((d : ℝ) / 4) * Real.Gamma ((d : ℝ) / 4) := by
      rw [add_comm, Real.Gamma_add_one hd4.ne']
    have hGs : Real.Gamma (1 + σ) = σ * Real.Gamma σ := by
      rw [add_comm, Real.Gamma_add_one hσ0.ne']
    have hw_rel : weylConst 1 d * Real.Gamma (1 + σ) =
        weylConst σ d *
          (Real.Gamma ((d : ℝ) / 2 + 1 + σ) / Real.Gamma ((d : ℝ) / 2 + 2)) := by
      unfold weylConst
      have h1 : (1 : ℝ) + 1 = 2 := by ring
      have h2 : (2 : ℝ) + (d : ℝ) / 2 = (d : ℝ) / 2 + 2 := by ring
      have h3 : (1 : ℝ) + σ + (d : ℝ) / 2 = (d : ℝ) / 2 + 1 + σ := by ring
      rw [h1, h2, h3, Real.Gamma_two]
      have hG1 : 0 < Real.Gamma ((d : ℝ) / 2 + 2) := Real.Gamma_pos_of_pos (by positivity)
      have hG2 : 0 < Real.Gamma ((d : ℝ) / 2 + 1 + σ) := Real.Gamma_pos_of_pos (by positivity)
      have hpi : 0 < (4 * Real.pi) ^ ((d : ℝ) / 2) := by positivity
      field_simp
    calc σ * (((d : ℝ) / 4) * (E ^ ((d : ℝ) / 4))⁻¹ *
          (weylConst 1 d * E ^ ((d : ℝ) / 2 + 1) * Z ε U κ E) *
          (E ^ ((d : ℝ) / 4 + σ - 1) *
            (Real.Gamma ((d : ℝ) / 4) * Real.Gamma σ / Real.Gamma ((d : ℝ) / 4 + σ))))
        = ((E ^ ((d : ℝ) / 4))⁻¹ * E ^ ((d : ℝ) / 2 + 1) * E ^ ((d : ℝ) / 4 + σ - 1)) *
            (weylConst 1 d * (σ * Real.Gamma σ)) *
            (((d : ℝ) / 4) * Real.Gamma ((d : ℝ) / 4)) / Real.Gamma ((d : ℝ) / 4 + σ) *
            Z ε U κ E := by ring
      _ = E ^ ((d : ℝ) / 2 + σ) *
            (weylConst σ d *
              (Real.Gamma ((d : ℝ) / 2 + 1 + σ) / Real.Gamma ((d : ℝ) / 2 + 2))) *
            Real.Gamma (1 + (d : ℝ) / 4) / Real.Gamma ((d : ℝ) / 4 + σ) * Z ε U κ E := by
          rw [hpow, ← hGs, hw_rel, ← hGd4]
      _ = weylConst σ d * E ^ ((d : ℝ) / 2 + σ) *
            (((Real.Gamma (1 + (d : ℝ) / 4) * Real.Gamma ((d : ℝ) / 2 + 1 + σ)) /
              (Real.Gamma ((d : ℝ) / 4 + σ) * Real.Gamma ((d : ℝ) / 2 + 2))) *
              Z ε U κ E) := by ring
  rw [hJ_split, mul_add, hterm1_eval, hterm2_eval, ← mul_add] at hJ_le_H
  have hws_pos : 0 < weylConst σ d * E ^ ((d : ℝ) / 2 + σ) := by
    have := weylConst_pos hσ0.le d
    positivity
  have hdiv_le := le_of_mul_le_mul_left hJ_le_H hws_pos
  have hnu : (1 : ℝ) ≤ (d : ℝ) / 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hgamma := gamma_ratio_ge_quarter hnu hσ0
  have hrat_ge : (1 : ℝ) / 4 ≤
      (Real.Gamma (1 + (d : ℝ) / 4) * Real.Gamma ((d : ℝ) / 2 + 1 + σ)) /
        (Real.Gamma ((d : ℝ) / 4 + σ) * Real.Gamma ((d : ℝ) / 2 + 2)) := by
    have h1 : ((d : ℝ) / 2) / 2 = (d : ℝ) / 4 := by ring
    have heq := hgamma.1.trans hgamma.2
    rwa [h1] at heq
  nlinarith

/-- Estimate (13.5) for all orders `0 ≤ σ ≤ 1` on `recordSet`. -/
theorem allOrdersAt_of_mem_recordSet (hd : 2 ≤ d) {ε N : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hN : 0 < N) {U : Set (Euc d)} (hU : IsFiniteVolOpen U) {κ : ℝ} (hκ : 0 ≤ κ)
    (hMeans93 : MeansOrderOneBound N U) {x : ℝ} (hx : x ∈ recordSet ε N U κ) :
    AllOrdersAt ε U κ (predict U (N * x)) := by
  have hd1 : 1 ≤ d := by omega
  intro σ hσ
  rcases hσ.1.eq_or_lt with rfl | hσ0
  · exact deficit_zero_ge_on_recordSet hd hε0 hε1 hN hU hκ hMeans93 hx
  · rcases hσ.2.eq_or_lt with rfl | hσ1
    · have hZ_pos := Z_pos_of_mem_recordSet hd1 hε0 hε1 hN hU hκ hMeans93 hx
      unfold Z at hZ_pos ⊢
      linarith
    · exact deficit_Ioo_ge_on_recordSet hd hε0 hε1 hN hU hκ hMeans93 hx hσ0 hσ1

/-- Main theorem of Section 13 ('Record energies' through 'All orders through one',
lines 1410--1466): assuming (13.3) and the cited `Means` bounds, with any ball-perimeter
multiplier `κ ∈ [1, 2]`, the record set `ℛ = recordSet ε N U κ` is a measurable subset of
`(x_0, 1)` of measure at least `ε^2 / 2^28` on which `E = P_{Nx}` is regular, `Z > 0`, and
estimate (13.5) holds for all orders `0 ≤ σ ≤ 1`. -/
theorem exists_record_family (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {N : ℝ} (hN : 0 < N) {U : Set (Euc d)} (hU : IsFiniteVolOpen U)
    {κ : ℝ} (hκ : κ ∈ Icc (1 : ℝ) 2)
    (hAver : AveragingBound ε N U κ)
    (hMeans93 : MeansOrderOneBound N U)
    (hMeans81 : MeansCountBound ε N U)
    (hMeans32 : MeansLossBound N U) :
    ∃ R : Set ℝ,
      MeasurableSet R ∧
      R ⊆ Ioo (x0 ε) 1 ∧
      ε ^ 2 / 2 ^ 28 ≤ volume.real R ∧
      ∀ x ∈ R,
        Regular U (predict U (N * x)) ∧
        0 < Z ε U κ (predict U (N * x)) ∧
        AllOrdersAt ε U κ (predict U (N * x)) := by
  have hd1 : 1 ≤ d := by omega
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ.1
  refine ⟨recordSet ε N U κ,
    measurableSet_recordSet ε N U κ,
    recordSet_subset ε N U κ,
    (recordSet_many hd hε0 hε1 hN hU hκ0 hAver hMeans93 hMeans81 hMeans32).2.2,
    fun x hx => ⟨hx.2.1,
      Z_pos_of_mem_recordSet hd1 hε0 hε1 hN hU hκ0 hMeans93 hx,
      allOrdersAt_of_mem_recordSet hd hε0 hε1 hN hU hκ0 hMeans93 hx⟩⟩

end Records

end DrumShape
