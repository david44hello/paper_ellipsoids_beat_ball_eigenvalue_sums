-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.LowCost

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open scoped ContDiff
variable {U : Set (Euc d)} {u : Euc d → ℝ}

theorem root_estimate {r z G : ℝ} (hr : 0 < r) (hz : z ≤ 1/2) (hg : 0 ≤ G) :
    Real.sqrt G ≤ r * (1-z)^2 + r⁻¹ * G := by
  have hs := Real.sqrt_nonneg G
  apply le_of_mul_le_mul_left _ hr
  rw [mul_add r,← mul_assoc r r⁻¹, mul_inv_cancel₀ hr.ne',one_mul]
  have h1 := sq_nonneg (r * (1-z) - Real.sqrt G)
  have h2 := mul_nonneg (mul_nonneg hr.le hs) (show 0 ≤ 1-2*z by linarith)
  nlinarith only [h1,h2,Real.sq_sqrt hg]

theorem layer_estimate (hU : IsFiniteVolOpen U) (hu : u ∈ testFunctions U)
    {E : ℝ} (he : 0 < E) :
    (∫ x in layer u, Real.sqrt (gradSq u x)) ≤ Real.sqrt E * cost U E⁻¹ u := by
  let r := Real.sqrt E
  have hr : 0 < r := Real.sqrt_pos.mpr he
  have hm : MeasurableSet (layer u) := measurableSet_Ioo.preimage hu.1.continuous.measurable
  have hs : layer u ⊆ U := by
    intro x hx
    exact hu.2.2 (subset_tsupport u (show u x ≠ 0 from (lt_trans (by norm_num) hx.1).ne'))
  have hg (x) : 0 ≤ gradSq u x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ha := mismatch_integrable hU hu
  have hb := grad_integrable hu
  have hA := (ha.mono_set hs).const_mul r
  have hB := (hb.integrableOn (s := layer u)).const_mul r⁻¹
  calc
    _ ≤ ∫ x in layer u, r*(1-u x)^2 + r⁻¹ * gradSq u x := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
        (hA.add hB) ?_
      filter_upwards [ae_restrict_mem hm] with x hx
      exact root_estimate hr hx.2.le (hg x)
    _ = r * (∫ x in layer u, (1-u x)^2) + r⁻¹ * (∫ x in layer u, gradSq u x) := by
      rw [integral_add hA hB, integral_const_mul,integral_const_mul]
    _ ≤ r * (∫ x in U, (1-u x)^2) + r⁻¹ * energy u := by
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ hr.le)
        (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hr.le))
      · exact setIntegral_mono_set ha (Eventually.of_forall fun x => sq_nonneg _)
          (Eventually.of_forall fun _ => @hs _)
      · exact setIntegral_le_integral hb (Eventually.of_forall hg)
    _ = _ := by
      have heq : r * E⁻¹ = r⁻¹ := by
        have hs' : r^2 = E := Real.sq_sqrt he.le
        field_simp
        <;> nlinarith
      unfold cost
      change _ = r * _
      rw [mul_add,← mul_assoc,heq]

theorem cut_error (hU : IsFiniteVolOpen U) (hu : u ∈ testFunctions U)
    {t : ℝ} (ht : t ≤ 1/2) {E : ℝ} (he : 0 < E) :
    vol (U \ {x | t < u x}) ≤ 4 * cost U E⁻¹ u := by
  let B := U \ {x | t < u x}
  have hs : B ⊆ U := Set.sdiff_subset
  have hm : MeasurableSet B := hU.1.measurableSet.diff
    (isOpen_lt continuous_const hu.1.continuous).measurableSet
  have hv : volume B ≠ ⊤ := ((measure_mono hs).trans_lt hU.2.2).ne
  have ha := mismatch_integrable hU hu
  have h1 : vol B ≤ 4 * ∫ x in B, (1-u x)^2 := by
    rw [← integral_const_mul]
    have hh : vol B = ∫ _x in B, (1:ℝ) := by simp [vol,Measure.real]
    rw [hh]
    refine setIntegral_mono_on (integrableOn_const hv) ((ha.mono_set hs).const_mul 4) hm ?_
    intro x hx
    have hl : u x ≤ t := le_of_not_gt hx.2
    nlinarith [sq_nonneg (u x-1/2)]
  have h2 := setIntegral_mono_set ha (Eventually.of_forall fun _ => sq_nonneg _)
    (show B ≤ᵐ[volume] U from Eventually.of_forall fun _ => @hs _)
  unfold cost
  linarith [mul_nonneg (inv_nonneg.mpr he.le) (energy_nonneg u)]

theorem inner_approximation (hd : 2 ≤ d) (hl : MeansLowerOne d) (hco : SmoothCoarea d)
    {M : ℝ} :
    ∃ K : ℝ, 0 < K ∧ ∀ (E : ℝ), 0 < E → ∀ U : Set (Euc d), UnitDomain U →
      energyCost (excess 1) E U ≤ M →
      ∃ V : Set (Euc d), IsOpen V ∧ Bornology.IsBounded V ∧ V ⊆ U ∧
        perimeter V ≤ ENNReal.ofReal K ∧ vol (U \ V) ≤ K / Real.sqrt E := by
  have hw := weylConst_pos zero_le_one d
  refine ⟨4*(3*|M|/weylConst 1 d+1),by positivity,?_⟩
  intro E he V hv hm
  obtain ⟨v,hv',hcost⟩ := test_at_scale hd hl hv he hm
  obtain ⟨t,ht,hp⟩ := hco v hv'.1 hv'.2.1
  have hs : {x | t < v x} ⊆ tsupport v := by
    intro x hx
    exact subset_tsupport v (show v x ≠ 0 from ((by linarith [ht.1] : 0 < t).trans hx).ne')
  have hf := unit_finite hv
  refine ⟨_,isOpen_lt continuous_const hv'.1.continuous,hv'.2.1.isBounded.subset hs,
    hs.trans hv'.2.2,hp.trans (ENNReal.ofReal_le_ofReal ?_),?_⟩
  · exact mul_le_mul_of_nonneg_left ((layer_estimate hf hv' he).trans hcost) (by norm_num)
  · rw [le_div_iff₀ (Real.sqrt_pos.mpr he)]
    linarith only [mul_le_mul_of_nonneg_right (cut_error hf hv' ht.2.le he)
      (Real.sqrt_nonneg E),hcost]

end DrumShape
