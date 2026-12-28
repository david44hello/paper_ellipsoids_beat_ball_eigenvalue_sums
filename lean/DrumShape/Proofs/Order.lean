-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.Examples

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

theorem betaFactor_pos {a σ : ℝ} (ha : 0 ≤ a) (hσ : a < σ) : 0 < betaFactor a σ :=
  div_pos (Real.Gamma_pos_of_pos (by linarith))
    (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))

theorem lift_comparison {a γ : ℝ} (ha : 0 ≤ a) (hγ : a < γ) (h1 : γ < 1)
    (hAL : LiftIdentity d) {U : Set (Euc d)} (hU : IsFiniteVolOpen U)
    (hpos : ∀ t : ℝ, 0 < t → 0 ≤ energyDeficit U a t) :
    (betaFactor a γ / betaFactor a 1) * excess 1 U ≤ excess γ U := by
  obtain ⟨hi,he⟩ := hAL U hU a γ ha hγ
  obtain ⟨hi1,he1⟩ := hAL U hU a 1 ha (hγ.trans h1)
  have hp := betaFactor_pos ha hγ
  have hp1 := betaFactor_pos ha (hγ.trans h1)
  rw [he,he1,← mul_assoc,div_mul_cancel₀ _ hp1.ne']
  apply mul_le_mul_of_nonneg_left _ hp.le
  apply setIntegral_mono_on hi1 hi measurableSet_Ioo
  intro t ht
  have ht0 := ht.1
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr ht.2) (sub_le_self _ ht0.le)
      (by linarith : γ-a-1 ≤ 1-a-1)) (hpos t ht0)

def CoerciveAt (d : ℕ) (γ : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ U : Set (Euc d), IsOpen U → volume U ≠ ⊤ →
    c * loss U 1 ≤ excess γ U

theorem coercive_lift (hd : 2 ≤ d) (hm : MeansBelow d)
    {a γ : ℝ} (ha : 0 ≤ a) (hγ : a < γ) (h1 : γ < 1)
    (hAL : LiftIdentity d)
    (hpos : ∀ U : Set (Euc d), IsFiniteVolOpen U → ∀ t : ℝ, 0 < t → 0 ≤ energyDeficit U a t) :
    CoerciveAt d γ := by
  obtain ⟨hc,hX⟩ := coercive_below hd (γ := 1) ⟨by norm_num,le_rfl⟩ hm
  have hp := div_pos (betaFactor_pos ha hγ) (betaFactor_pos ha (hγ.trans h1))
  refine ⟨_,mul_pos hp hc,?_⟩
  intro U ho hv
  by_cases he : U = ∅
  · have h0 : loss U 1 = 0 := le_antisymm
      ((loss_le_vol U zero_le_one).trans_eq (by simp [he,vol])) (loss_nonneg _ zero_le_one)
    have hg : γ ≠ 0 := (ha.trans_lt hγ).ne'
    rw [h0]
    simp [he,excess,riesz,hg,rieszMean,vol]
  have hU : IsFiniteVolOpen U :=
    ⟨ho,ho.measure_pos volume (Set.ne_empty_iff_nonempty.mp he),lt_top_iff_ne_top.mpr hv⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hX _ ho hv) hp.le).trans
    (lift_comparison ha hγ h1 hAL hU (hpos _ hU))

theorem coercive_above (hd : 2 ≤ d) {γ : ℝ} (hγ : 1 ≤ γ) (hm : MeansAbove d) :
    CoerciveAt d γ := by
  have hg : 0 < γ := by linarith
  have hw := weylConst_pos hg.le d
  have ht := timeScale_pos (d := d) (by omega) hg.le one_pos
  refine ⟨_,mul_pos hw (lt_min one_pos ht),?_⟩
  intro U ho hv
  by_cases he : U = ∅
  · have h0 : loss U 1 = 0 := le_antisymm
      ((loss_le_vol U zero_le_one).trans_eq (by simp [he,vol])) (loss_nonneg _ zero_le_one)
    rw [h0]
    simp [he,excess,riesz,hg.ne',rieszMean,vol]
  have hU : IsFiniteVolOpen U :=
    ⟨ho,ho.measure_pos volume (Set.ne_empty_iff_nonempty.mp he),lt_top_iff_ne_top.mpr hv⟩
  have heq : excess γ U = weylConst γ d * freq U γ 1 := by
    simp only [excess,freq,one_pow,Real.one_rpow,mul_one]
    field_simp
    <;> ring
  rw [heq,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((loss_lower U ht).trans (hm _ hU γ hγ)) hw.le

end DrumShape
