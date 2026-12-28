-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.Average

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Records
variable {U : Set (Euc d)} {ε κ z : ℝ}

def unitScale (U : Set (Euc d)) := (vol U) ^ (-(1:ℝ)/d)
def unitCopy (U : Set (Euc d)) := dilateSet (unitScale U) U

theorem unitScale_pos (hU : IsFiniteVolOpen U) : 0 < unitScale U :=
  Real.rpow_pos_of_pos hU.vol_pos _

theorem unitScale_power (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) :
    unitScale U ^ d = (vol U)⁻¹ := by
  have hdn : (d:ℝ) ≠ 0 := by positivity
  unfold unitScale
  rw [← Real.rpow_natCast,← Real.rpow_mul hU.vol_pos.le,div_mul_cancel₀ _ hdn,Real.rpow_neg_one]

theorem unitCopy_unit (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) : UnitDomain (unitCopy U) := by
  have hc := admissible_dilate hU (unitScale_pos hU)
  have hv : vol (unitCopy U) = 1 := by
    unfold unitCopy
    rw [vol_dilateSet (unitScale_pos hU), unitScale_power hd hU,inv_mul_cancel₀ hU.vol_pos.ne']
  exact ⟨hc.1,(ENNReal.ofReal_toReal hc.2.2.ne).symm.trans
    ((congrArg ENNReal.ofReal hv).trans ENNReal.ofReal_one)⟩

theorem cutoff_atTop (hd : 1 ≤ d) : Tendsto (cutoff d) atTop atTop := by
  have hp := weylConst_pos (σ := 0) le_rfl d
  have hd0 : 0 < d := hd
  exact (tendsto_rpow_atTop (by positivity : 0 < (2:ℝ)/d)).comp
    (tendsto_id.atTop_div_const hp)

theorem cutoff_pos {N : ℝ} (hN : 0 < N) : 0 < cutoff d N :=
  Real.rpow_pos_of_pos (div_pos hN (weylConst_pos le_rfl _)) _

theorem predict_scale {N : ℝ} (hN : 0 < N) (hU : IsFiniteVolOpen U) :
    predict U N = cutoff d N * unitScale U ^ 2 := by
  have hw := weylConst_pos (σ := 0) le_rfl d
  have hv := hU.vol_pos
  unfold predict cutoff unitScale
  rw [show N / (weylConst 0 d * vol U) = (N / weylConst 0 d) / vol U by ring,
    Real.div_rpow (div_pos hN hw).le hv.le,div_eq_mul_inv _ (vol U ^ ((2:ℝ)/d)),
    ← Real.rpow_neg hv.le,← Real.rpow_mul_natCast hv.le]
  congr 2
  push_cast
  ring

theorem dilate_twice (s r : ℝ) (U : Set (Euc d)) :
    dilateSet s (dilateSet r U) = dilateSet (s*r) U := by
  ext x
  change (r⁻¹ • s⁻¹ • x ∈ U) ↔ (s*r)⁻¹ • x ∈ U
  rw [smul_smul,mul_inv_rev]

theorem norm_order_two (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) {N : ℝ} (hN : 0 < N) :
    energyDeficit U 2 (predict U N) =
    (unitScale U)^4 * energyDeficit (unitCopy U) 2 (cutoff d N) := by
  have hT := cutoff_pos (d := d) hN
  have hr := unitScale_pos hU
  have hpred := predict_pos hU hN
  unfold energyDeficit
  rw [scaling_excess hpred (by norm_num : (0:ℝ)<2),scaling_excess hT (by norm_num : (0:ℝ)<2),
    predict_scale hN hU,Real.sqrt_mul hT.le,Real.sqrt_sq hr.le]
  unfold unitCopy
  rw [dilate_twice]
  norm_num
  <;> ring

theorem secondTerm_scale (hd : 1 ≤ d) (hA : AreaScaling d) (hU : IsFiniteVolOpen U)
    {N : ℝ} (hN : 0 < N) :
    secondTerm U (predict U N) = (unitScale U)^4 *
      (weylConst 2 (d-1)/4 * ballArea d * cutoff d N ^ surfacePower d 2) := by
  have hT := cutoff_pos (d := d) hN
  have hv := hU.vol_pos
  have hd' : 0 < (d:ℝ) := by positivity
  have he : vol U ^ (1 - 1/(d:ℝ)) * (unitScale U ^ 2) ^ surfacePower d 2 =
      unitScale U ^ 4 := by
    unfold unitScale
    rw [← Real.rpow_mul_natCast hv.le,← Real.rpow_mul hv.le,← Real.rpow_add hv,
      ← Real.rpow_mul_natCast hv.le]
    congr 1
    push_cast
    unfold surfacePower
    field_simp
    <;> ring
  unfold secondTerm
  rw [predict_scale hN hU,hA U hU,Real.mul_rpow hT.le (sq_nonneg _),← he]
  ring

theorem normalized_average (hd : 2 ≤ d) (hA : AreaScaling d) (hU : IsFiniteVolOpen U)
    {N : ℝ} (hN : 0 < N) :
    AveragingBound ε N U κ ↔
      (1-ε/16) * κ * (weylConst 2 (d-1)/4 * ballArea d) ≤
        energyCost (excess 2) (cutoff d N) (unitCopy U) := by
  have hd1 : 1 ≤ d := by omega
  have hT := cutoff_pos (d := d) hN
  have hp := unitScale_pos hU
  have hv := unitCopy_unit hd1 hU
  have hv' : vol (unitCopy U) = 1 := by simp [vol,hv.2]
  rw [averaging_iff hd hU hN,secondTerm_scale hd1 hA hU hN,norm_order_two hd1 hU hN,
    norm_cost (by norm_num : (0:ℝ)<2) hT hv,le_div_iff₀ (Real.rpow_pos_of_pos hT _)]
  rw [mul_left_comm, ← mul_assoc ((1-ε/16)*κ), mul_le_mul_iff_right₀
    (pow_pos hp 4)]
  unfold energyDeficit mainTerm
  rw [hv',mul_one]

end DrumShape
