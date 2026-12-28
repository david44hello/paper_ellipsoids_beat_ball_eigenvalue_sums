-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.Shift

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Records
variable {U : Set (Euc d)} {ε κ z : ℝ}

def advanced (ε κ : ℝ) (U : Set (Euc d)) (j : ℕ) : ℝ :=
  predict U (j * (1 + (1-ε) * (κ * boundaryShift U j)))

theorem predict_le (hU : IsFiniteVolOpen U) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    predict U x ≤ predict U y := by
  unfold predict
  have hp := hU.vol_pos
  have hw := weylConst_pos (σ := 0) le_rfl d
  exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hxy (by positivity))
    (by positivity)

theorem count_deficit (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (hz : 0 < z) :
    deficit U 0 (predict U z) =
      vol U - dirichletCount U (predict U z) * vol U / z := by
  have hL := weylConst_pos (σ := 0) le_rfl d
  have hv := hU.vol_pos
  simp only [deficit,add_zero,riesz,ite_true,predict_rpow_nu (by omega : 1 ≤ d) hU hz.le]
  field_simp

theorem shift_at_zero (hU : IsFiniteVolOpen U) (hz : 0 < z) :
    surfaceRatio 0 d * scaledPerim U κ / Real.sqrt (predict U z) =
    κ * boundaryShift U z * vol U := by
  have hv := hU.vol_pos
  have he := predict_pos hU hz
  unfold boundaryShift scaledPerim
  field_simp

theorem below_record (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) (hz : 0 < z)
    (hε : 0 < ε) (hq : 0 ≤ κ * boundaryShift U z)
    (hs : 0 < Z ε U κ (predict U z)) (ho : AllOrdersAt ε U κ (predict U z)) :
    dirichletCount U (predict U z) < lowerRank ε z (κ * boundaryShift U z) := by
  have h := ho 0 ⟨le_rfl,zero_le_one⟩
  rw [count_deficit hd hU hz, mul_assoc (1-ε/8), mul_div_assoc,
    shift_at_zero hU hz] at h
  have hv := hU.vol_pos
  have hl : (dirichletCount U (predict U z):ℝ) * vol U / z <
      vol U - (1-ε/2) * (κ * boundaryShift U z * vol U) := by
    linarith only [h,hs,mul_nonneg hε.le (mul_nonneg hq hv.le)]
  rw [div_lt_iff₀ hz] at hl
  apply lt_of_mul_lt_mul_right _ hv.le
  unfold lowerRank
  linarith only [hl]

theorem advance_to_record (hd : 2 ≤ d) (hA : AreaScaling d) (hp : 0 < ballArea d)
    (hU : IsFiniteVolOpen U) (he : ε ∈ Ioo (0:ℝ) (1/2)) (hk : 0 ≤ κ) (hz : 0 < z)
    (hq : 0 ≤ κ * boundaryShift U z) {j : ℕ} (hj : 0 < (j:ℝ))
    (hj' : (j:ℝ) ≤ upperRank ε z (κ * boundaryShift U z)) :
    advanced ε κ U j ≤ predict U z := by
  have h1 : 0 ≤ 1-ε := by linarith [he.2]
  have h2 : 0 ≤ 1-3*ε/4 := by linarith [he.2]
  have h3 : (j:ℝ) ≤ z := hj'.trans (mul_le_of_le_one_right hz.le (sub_le_self _ (mul_nonneg h2 hq)))
  have hs := grow_shift hd hA hp hU hj h3
  have h4 := mul_le_mul_of_nonneg_left hs (mul_nonneg h1 hk)
  have h5 : 0 ≤ boundaryShift U j := (shift_formula hA hU hj).symm ▸
    div_nonneg (shiftConstant_pos hp).le (Real.rpow_nonneg hj.le _)
  apply predict_le hU (by positivity)
  unfold upperRank at hj'
  linarith only [h4,hj',mul_nonneg he.1.le (mul_nonneg hz.le hq)]

theorem advanced_rank (hd : 2 ≤ d) (hA : AreaScaling d) (hp : 0 < ballArea d)
    (hU : IsFiniteVolOpen U) (he : ε ∈ Ioo (0:ℝ) (1/2)) (hk : 0 ≤ κ) (hz : 0 < z)
    (hq : 0 ≤ κ * boundaryShift U z) (hs : 0 < Z ε U κ (predict U z))
    (ho : AllOrdersAt ε U κ (predict U z)) {j : ℕ}
    (hj : (j:ℝ) ∈ Icc (lowerRank ε z (κ * boundaryShift U z))
      (upperRank ε z (κ * boundaryShift U z))) :
    advanced ε κ U j < dirichletEig U j := by
  have hc : dirichletCount U (predict U z) < j := by
    exact_mod_cast ((below_record hd hU hz he.1 hq hs ho).trans_le hj.1)
  have hj0 : 0 < j := by omega
  exact lt_of_le_of_lt (advance_to_record hd hA hp hU he hk hz hq
    (by exact_mod_cast hj0) hj.2) ((dirichletCount_lt_iff_lt_eig (by omega) hU hj0).mp hc)

end DrumShape
