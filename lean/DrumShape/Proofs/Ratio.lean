-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.Order

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

variable {U : Set (Euc d)} {σ : ℝ}

theorem admissible_ne (h : IsFiniteVolOpen U) : U ≠ ∅ := by
  rintro rfl
  simpa using h.2.1

theorem unit_riesz_le (hd : 1 ≤ d) (h : IsFiniteVolOpen U) (hσ : 0 ≤ σ) :
    riesz U σ 1 ≤ (dirichletCount U 1 : ℝ) := by
  rcases hσ.eq_or_lt with h0 | h0
  · subst σ; simp [riesz]
  simp only [riesz,ite_eq_right h0.ne',rieszMean,ite_eq_right (admissible_ne h)]
  rw [tsum_eq_sum (s := Finset.range (dirichletCount U 1))]
  · calc
      _ ≤ ∑ _k ∈ Finset.range (dirichletCount U 1), (1:ℝ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact Real.rpow_le_one (le_max_right _ _) (max_le
          (sub_le_self _ (dirichletEig0_nonneg U k)) zero_le_one) hσ
      _ = _ := by simp
  · intro k hk
    have hle := not_lt.mp (mt Finset.mem_range.mpr hk)
    have he : 1 < dirichletEig0 U k := by
      simpa [dirichletEig] using (dirichletCount_lt_iff_lt_eig hd h (E := 1)
        (n := k+1) (by omega)).mp (by omega)
    rw [max_eq_right (sub_nonpos.mpr he.le),Real.zero_rpow h0.ne']

theorem ratio_bounded (hd : 1 ≤ d) (family : Family) (hσ : 0 ≤ σ) :
    BddAbove {z | ∃ U : Set (Euc d), Admissible family U ∧ z = normalizedRiesz U σ} := by
  let K := Real.exp (1*1) * (4*Real.pi*1)^(-(d:ℝ)/2)
  have hw := weylConst_pos hσ d
  refine ⟨K / weylConst σ d,?_⟩
  rintro z ⟨V,hV,rfl⟩
  have hp := hV.1.vol_pos
  have he : riesz V σ 1 ≤ K * vol V := by
    refine (unit_riesz_le hd hV.1 hσ).trans ?_
    unfold K
    rw [mul_assoc]
    exact closed_count_le hd hV.1.1 hV.1.2.2.ne one_pos 1
  unfold normalizedRiesz
  rw [div_le_div_iff₀ (by positivity) hw]
  linarith only [mul_le_mul_of_nonneg_right he hw.le]

theorem sharp_one (hd : 1 ≤ d) {family : Family} (hσ : 0 ≤ σ)
    (hc : bestRatio d family σ = 1) (hU : Admissible family U) :
    riesz U σ 1 ≤ weylConst σ d * vol U := by
  have h : normalizedRiesz U σ ≤ bestRatio d family σ :=
    le_csSup (ratio_bounded hd family hσ) ⟨U,hU,rfl⟩
  rw [hc] at h
  exact (div_le_one (mul_pos (weylConst_pos hσ d) hU.1.vol_pos)).mp h

theorem admissible_dilate (hU : IsFiniteVolOpen U) {r : ℝ} (hr : 0 < r) :
    IsFiniteVolOpen (dilateSet r U) := by
  have hv := Measure.addHaar_preimage_smul (volume : Measure (Euc d)) (inv_ne_zero hr.ne') U
  rw [finrank_euclideanSpace_fin,inv_pow,inv_inv,abs_of_pos (pow_pos hr d)] at hv
  have ho : IsOpen (dilateSet r U) :=
    hU.1.preimage (show Continuous (fun x : Euc d => r⁻¹ • x) by fun_prop)
  refine ⟨ho,?_⟩
  change 0 < volume ((fun x : Euc d => r⁻¹ • x) ⁻¹' U) ∧
    volume ((fun x : Euc d => r⁻¹ • x) ⁻¹' U) < ⊤
  rw [hv]
  exact ⟨ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (pow_pos hr d)).ne' hU.2.1.ne',
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hU.2.2⟩

theorem sharp_all (hd : 1 ≤ d) (hσ : 0 ≤ σ)
    (hc : bestRatio d .unrestricted σ = 1) (hU : IsFiniteVolOpen U)
    {E : ℝ} (hE : 0 < E) : 0 ≤ energyDeficit U σ E := by
  have hr := Real.sqrt_pos.mpr hE
  have hs := sharp_one hd hσ hc (U := dilateSet (Real.sqrt E) U)
    ⟨admissible_dilate hU hr,trivial⟩
  rcases hσ.eq_or_lt with h | h
  · subst σ
    simp only [riesz,ite_true] at hs
    rw [dirichletCount_dilateSet hr,Real.sq_sqrt hE.le,mul_one,vol_dilateSet hr,
      Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hE.le] at hs
    unfold energyDeficit
    simp only [riesz,ite_true,add_zero]
    rw [show (1:ℝ)/2*d = (d:ℝ)/2 by ring] at hs
    exact sub_nonneg.mpr (by linarith)
  · unfold energyDeficit
    rw [scaling_excess hE h]
    exact mul_nonneg (Real.rpow_nonneg hE.le _) (sub_nonneg.mpr hs)

end DrumShape
