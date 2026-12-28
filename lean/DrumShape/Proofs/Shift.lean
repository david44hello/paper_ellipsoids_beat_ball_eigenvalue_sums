-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.Records
public import DrumShape.Proofs.Windows
public import DrumShape.Proofs.Value

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Records

def AreaScaling (d : ℕ) : Prop :=
  ∀ U : Set (Euc d), IsFiniteVolOpen U →
    (perimeter (equalVolBall U)).toReal = ballArea d * vol U ^ (1 - 1 / (d:ℝ))

theorem shiftConstant_pos (h : 0 < ballArea d) : 0 < shiftConstant d := by
  unfold shiftConstant
  have := surfaceRatio_pos le_rfl d
  have := weylConst_pos le_rfl d
  positivity

theorem sqrt_predict {U : Set (Euc d)} (hU : IsFiniteVolOpen U) {y : ℝ} (hy : 0 < y) :
    Real.sqrt (predict U y) = y ^ (1/(d:ℝ)) /
      (weylConst 0 d ^ (1/(d:ℝ)) * vol U ^ (1/(d:ℝ))) := by
  have hL := weylConst_pos (σ := 0) le_rfl d
  have hv := hU.vol_pos
  unfold predict
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity),
    show (2/(d:ℝ))*(1/2) = 1/(d:ℝ) by ring,Real.div_rpow hy.le (by positivity),
    Real.mul_rpow hL.le hv.le]

theorem shift_formula (hA : AreaScaling d) {U : Set (Euc d)} (hU : IsFiniteVolOpen U)
    {y : ℝ} (hy : 0 < y) :
    boundaryShift U y = shiftConstant d / y ^ (1 / (d:ℝ)) := by
  have hL := weylConst_pos (σ := 0) le_rfl d
  have hv := hU.vol_pos
  unfold boundaryShift shiftConstant
  rw [hA U hU, sqrt_predict hU hy, Real.rpow_sub hv 1,Real.rpow_one]
  field_simp

theorem shift_mul (hA : AreaScaling d) {U : Set (Euc d)} (hU : IsFiniteVolOpen U)
    {y : ℝ} (hy : 0 < y) : y * boundaryShift U y = shiftConstant d * rankPower d y := by
  unfold rankPower
  rw [shift_formula hA hU hy,Real.rpow_sub hy,Real.rpow_one]
  ring

theorem grow_shift (hd : 2 ≤ d) (hA : AreaScaling d) (hp : 0 < ballArea d)
    {U : Set (Euc d)} (hU : IsFiniteVolOpen U) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    x * boundaryShift U x ≤ y * boundaryShift U y := by
  have hd' : 1 < (d:ℝ) := by exact_mod_cast (show 1 < d by omega)
  rw [shift_mul hA hU hx,shift_mul hA hU (hx.trans_le hxy)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le hxy
    (sub_nonneg.mpr ((div_le_one (by linarith : 0 < (d:ℝ))).mpr hd'.le))) (shiftConstant_pos hp).le

theorem uniform_shift (hd : 2 ≤ d) (hA : AreaScaling d) (hp : 0 < ballArea d)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ N : ℝ in atTop, ∀ U : Set (Euc d), IsFiniteVolOpen U → ∀ z : ℝ, δ*N ≤ z →
      0 < boundaryShift U z ∧ 2 * boundaryShift U z ≤ η := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hK := shiftConstant_pos hp
  have hg : Tendsto (fun N : ℝ => (δ*N)^(1/(d:ℝ))) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 1/(d:ℝ))).comp
      (tendsto_id.const_mul_atTop hδ)
  filter_upwards [hg.eventually (eventually_ge_atTop (2*shiftConstant d/η)),
    eventually_gt_atTop 0] with N hN h0 U hU z hz
  have hpz := (mul_pos hδ h0).trans_le hz
  rw [shift_formula hA hU hpz]
  refine ⟨by positivity,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm η,← div_le_iff₀ hη]
  exact hN.trans (Real.rpow_le_rpow (mul_pos hδ h0).le hz (by positivity))

theorem shift_window (hd : 2 ≤ d) (hA : AreaScaling d) (hp : 0 < ballArea d)
    {ε : ℝ} (he : ε ∈ Ioo (0:ℝ) (1/2)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℝ in atTop, ∀ U : Set (Euc d), IsFiniteVolOpen U →
      ∀ κ ∈ Icc (1:ℝ) 2, ∀ x ∈ Ioo (x0 ε) 1,
      (κ * boundaryShift U (N*x) ∈ Icc (0:ℝ) (ε/1024)) ∧
        c * rankPower d N + 1 ≤ ε * (N*x * (κ * boundaryShift U (N*x))) / 4 := by
  have h0 := (x0_bounds he.1 he.2).1
  have he0 := he.1
  have hs := shiftConstant_pos hp
  let c := ε * shiftConstant d * rankPower d (x0 ε) / 8
  have hc : 0 < c := by unfold c rankPower; positivity
  refine ⟨c,hc,?_⟩
  filter_upwards [uniform_shift hd hA hp h0 (by positivity : 0 < ε/1024),
    (rankPower_grows hd).eventually (eventually_ge_atTop (1/c)),eventually_gt_atTop 0]
    with N hN hg hn U hu κ hk x hx
  have hx' : x0 ε * N ≤ N*x := by rw [mul_comm N]; gcongr; exact hx.1.le
  have hpos := mul_pos h0 hn
  obtain ⟨h1,h2⟩ := hN U hu _ hx'
  have hk0 := zero_lt_one.trans_le hk.1
  refine ⟨⟨(mul_pos hk0 h1).le,(mul_le_mul_of_nonneg_right hk.2 h1.le).trans h2⟩,?_⟩
  have h3 := grow_shift hd hA hp hu hpos hx'
  rw [shift_mul hA hu hpos] at h3
  have h4 : 1 ≤ c * rankPower d N := by rw [mul_comm]; exact (div_le_iff₀ hc).mp hg
  have h5 : 2 * c * rankPower d N =
      ε * (shiftConstant d * rankPower d (x0 ε*N)) / 4 := by
    unfold c rankPower
    rw [Real.mul_rpow h0.le hn.le]
    ring
  have h6 : N*x * boundaryShift U (N*x) ≤ N*x*(κ*boundaryShift U (N*x)) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h1.le hk.1) (hpos.le.trans hx')
  linarith only [h4,h5,mul_le_mul_of_nonneg_left (h3.trans h6) he0.le]

end DrumShape
