-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.Normalize

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Records
variable {U : Set (Euc d)} {ε κ z : ℝ}

open Asymptotics

theorem norm_limit (h : ShapesTwo d) :
    Tendsto (normOpt d 2) atTop (𝓝 (weylConst 2 (d-1) / 4 * ballArea d)) := by
  have hp : ∀ᶠ E : ℝ in atTop, E ^ surfacePower d 2 ≠ 0 :=
    (eventually_gt_atTop 0).mono fun _ he => (Real.rpow_pos_of_pos he _).ne'
  have ht := (isLittleO_iff_tendsto' (hp.mono fun _ he hh => (he hh).elim)).mp h
  have hs := (tendsto_const_nhds (x := weylConst 2 (d-1) / 4 * ballArea d)).sub ht
  rw [sub_zero] at hs
  apply hs.congr'
  filter_upwards [hp] with E hE
  unfold normOpt mainTerm
  field_simp
  <;> ring

theorem opt_bounded (hd : 1 ≤ d) {E : ℝ} (hE : 0 < E) :
    BddAbove {x | ∃ U : Set (Euc d), IsOpen U ∧ volume U = 1 ∧ x = riesz U 2 E} := by
  refine ⟨E^2 * (Real.exp (E*1) * ((4*Real.pi*1)^(-(d:ℝ)/2) * 1)),?_⟩
  rintro _ ⟨V,ho,hv,rfl⟩
  have hV : IsFiniteVolOpen V := ⟨ho,by simp [hv],by simp [hv]⟩
  have hc := closed_count_le hd ho hV.2.2.ne one_pos E
  rw [show vol V = 1 by simp [vol,hv]] at hc
  rw [riesz_finite hd hV (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ ∑ _i ∈ Finset.range (dirichletCount V E), E^2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      norm_num
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le
        (sub_le_self _ (dirichletEig0_nonneg V i)) hE.le) 2
    _ = E^2 * dirichletCount V E := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (sq_nonneg _)

theorem normalized_le_unit_cost (hd : 1 ≤ d) {E : ℝ} (hE : 0 < E)
    (hU : UnitDomain U) : normOpt d 2 E ≤ energyCost (excess 2) E U := by
  have h : riesz U 2 E ≤ optimum d 2 E := le_csSup (opt_bounded hd hE) ⟨U,hU.1,hU.2,rfl⟩
  rw [norm_cost (by norm_num : (0:ℝ)<2) hE hU]
  exact div_le_div_of_nonneg_right (sub_le_sub_left h _) (Real.rpow_nonneg hE.le _)

theorem average_at_one (hd : 2 ≤ d) (hP : 0 < ballArea d) (hA : AreaScaling d)
    (h : ShapesTwo d) : AverageAtOne d := by
  intro ε he
  let b := weylConst 2 (d-1)/4 * ballArea d
  have hb : 0 < b := mul_pos (div_pos (weylConst_pos (by norm_num) _) (by norm_num)) hP
  have hl : (1-ε/16)*1*b < b := by nlinarith [he.1]
  have ht := (norm_limit h).comp (cutoff_atTop (d := d) (by omega))
  filter_upwards [ht.eventually (lt_mem_nhds hl),eventually_gt_atTop 0] with N hN hn V hv
  apply (normalized_average hd hA hv hn).mpr
  exact hN.le.trans (normalized_le_unit_cost (by omega) (cutoff_pos hn)
    (unitCopy_unit (by omega) hv))

end DrumShape
