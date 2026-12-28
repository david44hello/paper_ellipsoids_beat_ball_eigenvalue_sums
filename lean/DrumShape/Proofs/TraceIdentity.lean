-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.Laplace

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Classical
variable {U : Set (Euc d)} {t : ℝ}

theorem main_transform (ht : 0 < t) (U : Set (Euc d)) :
    IntegrableOn (fun x => Real.exp (-(t*x)) * (weylConst 0 d * vol U * x^((d:ℝ)/2))) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), Real.exp (-(t*x)) * (weylConst 0 d * vol U * x^((d:ℝ)/2))) =
      vol U / heatScale d t := by
  let ν := (d:ℝ)/2
  have hν : 0 < ν+1 := by unfold ν;positivity
  let f := fun x => x^ν * Real.exp (-(t*x))
  have he : (∫ x in Ioi (0:ℝ), f x) = (1/t)^(ν+1) * Real.Gamma (ν+1) := by
    simpa only [add_sub_cancel_right] using Real.integral_rpow_mul_exp_neg_mul_Ioi hν ht
  have hg := Real.Gamma_pos_of_pos hν
  have hi : IntegrableOn f (Ioi 0) := by
    by_contra hn
    have hpos : 0 < (1/t)^(ν+1) * Real.Gamma (ν+1) := by positivity
    exact hpos.ne' (he.symm.trans (integral_undef hn))
  have hf : (fun x => Real.exp (-(t*x)) * (weylConst 0 d * vol U * x^((d:ℝ)/2))) =
      fun x => (weylConst 0 d * vol U) * f x := by
    ext x
    unfold f ν
    ring
  rw [hf]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,he]
  unfold heatScale weylConst
  rw [add_zero,Real.Gamma_one,add_comm (1:ℝ) ((d:ℝ)/2),Real.mul_rpow
    (show 0 ≤ 4*Real.pi by positivity) ht.le,one_div t,Real.inv_rpow ht.le,
    Real.rpow_add ht,Real.rpow_one]
  unfold ν at *
  field_simp

theorem trace_representation (hd : 2 ≤ d) : TraceRepresentation d := by
  intro V hV s hs
  obtain ⟨hi,he⟩ := main_transform hs V
  obtain ⟨hj,hf⟩ := count_transform (by omega) hV hs
  simp only [energyDeficit,add_zero,riesz,ite_true,mul_sub]
  refine ⟨hi.sub hj,?_⟩
  rw [integral_sub hi hj,he,hf]
  unfold traceLoss heatScale
  have hp := Real.rpow_pos_of_pos (show 0 < 4*Real.pi*s by positivity) ((d:ℝ)/2)
  field_simp
  <;> ring

theorem lemma_8_1 (hd : 2 ≤ d) (hAL : LiftIdentity d) (hc : SignedCount d)
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) :
    ∃ J : HeatSum, ∀ U : Set (Euc d), IsOpen U → volume U ≠ ⊤ →
      |J.value U - excess γ U| ≤ η * loss U 1 := by
  obtain ⟨J,hJ⟩ := approximate_positive hd hAL hc (trace_representation hd) hγ hη
  refine ⟨J,?_⟩
  intro V ho hv
  by_cases h : V = ∅
  · have h0 : J.value V = 0 := by simp [HeatSum.value,traceLoss,heatTrace,vol,h]
    have hx : excess γ V = 0 := by simp [excess,vol,h,riesz,rieszMean,hγ.ne']
    rw [h0,hx,sub_zero,abs_zero]
    exact mul_nonneg hη.le (loss_nonneg V zero_le_one)
  exact hJ V ⟨ho,ho.measure_pos volume (Set.ne_empty_iff_nonempty.mp h),hv.lt_top⟩

end DrumShape
