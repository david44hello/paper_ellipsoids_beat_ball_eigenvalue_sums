-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import Drum.Proofs.Variational

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

theorem scaling_riesz {R γ : ℝ} (hR : 0 < R) (hγ : 0 < γ) (U : Set (Euc d)) :
    riesz U γ (R^2) = (R^2) ^ γ * riesz (dilateSet R U) γ 1 := by
  have he : dilateSet R U = ∅ ↔ U = ∅ := by
    constructor
    · intro h
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      have hm : R • x ∈ dilateSet R U := by
        change R⁻¹ • R • x ∈ U
        rwa [inv_smul_smul₀ hR.ne']
      simp [h] at hm
    · rintro rfl
      ext
      simp [dilateSet]
  unfold riesz rieszMean
  rw [ite_eq_right hγ.ne', ite_eq_right hγ.ne']
  by_cases h : U = ∅
  · rw [ite_eq_left h,ite_eq_left (he.mpr h),mul_zero]
  rw [ite_eq_right h,ite_eq_right (mt he.mp h), ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  have hp : 0 < R^2 := by positivity
  rw [← Real.mul_rpow hp.le (le_max_right _ _), mul_max_of_nonneg _ _ hp.le,
    mul_zero, dirichletEig0_dilateSet hR, zpow_neg, zpow_ofNat, mul_sub, mul_one,
    ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]

theorem scaling_excess {E γ : ℝ} (hE : 0 < E) (hγ : 0 < γ) (U : Set (Euc d)) :
    weylConst γ d * vol U * E ^ ((d:ℝ)/2+γ) - riesz U γ E =
      E ^ γ * excess γ (dilateSet (Real.sqrt E) U) := by
  have h := scaling_riesz (Real.sqrt_pos.mpr hE) hγ U
  rw [Real.sq_sqrt hE.le] at h
  unfold excess
  rw [h, vol_dilateSet (Real.sqrt_pos.mpr hE), Real.rpow_add hE,
    Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hE.le, show (1:ℝ)/2*d = (d:ℝ)/2 by ring]
  ring
end DrumShape
