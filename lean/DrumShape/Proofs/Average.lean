-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.Stable
public import DrumShape.Proofs.Threshold

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Records
variable {U : Set (Euc d)} {ε κ z : ℝ}

theorem weyl_two (d : ℕ) :
    ((d:ℝ)/2+2) * weylConst 2 d = 2 * weylConst 1 d := by
  have hp : 0 < 2+(d:ℝ)/2 := by positivity
  have hg : Real.Gamma (3+(d:ℝ)/2) = (2+(d:ℝ)/2) * Real.Gamma (2+(d:ℝ)/2) := by
    rw [show (3:ℝ)+d/2 = (2+(d:ℝ)/2)+1 by ring,Real.Gamma_add_one hp.ne']
  have h3 : Real.Gamma 3 = 2 := by
    rw [show (3:ℝ) = 2+1 by norm_num,Real.Gamma_add_one (by norm_num),Real.Gamma_two,mul_one]
  have hg' := Real.Gamma_pos_of_pos hp
  have hπ : 0 < (4*Real.pi)^((d:ℝ)/2) := by positivity
  unfold weylConst
  rw [show (1:ℝ)+2 = 3 by norm_num,show (1:ℝ)+1 = 2 by norm_num,h3,Real.Gamma_two,hg]
  field_simp
  <;> ring

theorem twice_integral_model (hd : 1 ≤ d) (U : Set (Euc d)) (κ : ℝ)
    {E : ℝ} (hE : 0 < E) :
    2 * (∫ t in (0:ℝ)..E, G U κ t) =
      weylConst 2 (d-1) / 4 * scaledPerim U κ * E ^ surfacePower d 2 := by
  have hw := weylConst_pos zero_le_one d
  have hf : ((d-1:ℕ):ℝ) = (d:ℝ)-1 := by rw [Nat.cast_sub hd,Nat.cast_one]
  have hb := weyl_two (d-1)
  rw [hf] at hb
  have hpos : 0 < (d:ℝ)/2+1/2+1 := by positivity
  have he : surfacePower d 2 = (d:ℝ)/2+1/2+1 := by unfold surfacePower;ring
  simp_rw [G_eq_weylConst_one hd]
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow hpos.ne',sub_zero,he]
  unfold surfaceRatio
  have hfactor : 2 * weylConst 1 (d-1) = ((d:ℝ)/2+1/2+1) * weylConst 2 (d-1) := by
    rw [← hb]; ring
  field_simp
  linarith only [congrArg (fun y => y * scaledPerim U κ) hfactor]

theorem twice_integral_H (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) {E : ℝ} (hE : 0 < E) :
    2 * (∫ t in (0:ℝ)..E, H U t) = energyDeficit U 2 E := by
  let f : ℝ → ℝ := fun x => E-x
  have hlip : LipschitzOnWith 1 f (uIcc 0 E) := by
    refine LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
    simp only [f,Real.dist_eq,NNReal.coe_one,one_mul]
    rw [show E-x-(E-y) = -(x-y) by ring,abs_neg]
  have hi := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul
    hlip.absolutelyContinuousOnInterval (absolutelyContinuousOnInterval_H hd hU le_rfl hE.le)
  have hzero : H U 0 = 0 := by
    have hp : 0 < (d:ℝ)/2+1 := by positivity
    simp [H,Real.zero_rpow hp.ne']
  have hdv (x : ℝ) : deriv f x = -1 := by
    exact ((hasDerivAt_id' x).const_sub E).deriv
  simp only [hdv,hzero,neg_one_mul,intervalIntegral.integral_neg] at hi
  change (∫ t in (0:ℝ)..E, (E-t) * deriv (H U) t) =
    (E-E)*H U E - (E-0)*0 - -(∫ t in (0:ℝ)..E, H U t) at hi
  rw [sub_self,zero_mul,mul_zero,sub_zero,zero_sub,neg_neg] at hi
  have he := (deficit_mul_eq_integral_deriv_H hd hU (by norm_num : (0:ℝ)<2) hE).2
  simp only [show (2:ℝ)-1 = 1 by norm_num,Real.rpow_one,
    mul_comm (deriv (H U) _) (E-_)] at he
  rw [hi] at he
  have hp : 0 < weylConst 2 d * E ^ ((d:ℝ)/2+2) :=
    mul_pos (weylConst_pos (by norm_num) _) (Real.rpow_pos_of_pos hE _)
  rw [← he, deficit, mul_sub, mul_div_cancel₀ _ hp.ne']
  unfold energyDeficit
  ring

def secondTerm (U : Set (Euc d)) (E : ℝ) :=
  weylConst 2 (d-1) / 4 * (perimeter (equalVolBall U)).toReal * E ^ surfacePower d 2

theorem averaging_iff (hd : 2 ≤ d) (hU : IsFiniteVolOpen U) {N : ℝ} (hN : 0 < N) :
    AveragingBound ε N U κ ↔
      (1-ε/16) * κ * secondTerm U (predict U N) ≤ energyDeficit U 2 (predict U N) := by
  have ht := predict_pos hU hN
  unfold AveragingBound
  rw [← mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2),twice_integral_H (by omega) hU ht,
      mul_left_comm,twice_integral_model (by omega) U κ ht]
  unfold secondTerm scaledPerim
  ring_nf

end DrumShape
