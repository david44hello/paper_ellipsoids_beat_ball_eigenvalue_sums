-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.CellValue
public import DrumShape.Proofs.Examples

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open scoped RealInnerProductSpace

private lemma polyFit_facets_open (F : Finset (Euc d)) (t : ℝ) :
    IsOpen (facets F t) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
      simp [facets]
  | @insert v F hv ih =>
      have heq :
          facets (insert v F) t = {x | inner ℝ v x < t} ∩ facets F t := by
        ext x
        simp [facets]
      rw [heq]
      exact (isOpen_lt (continuous_const.inner continuous_id) continuous_const).inter ih

private lemma polyFit_facets_convex (F : Finset (Euc d)) (t : ℝ) :
    Convex ℝ (facets F t) := by
  intro x hx y hy a b ha hb hab
  change ∀ v ∈ F, inner ℝ v (a • x + b • y) < t
  intro v hv
  have hx' : inner ℝ v x < t := hx v hv
  have hy' : inner ℝ v y < t := hy v hv
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  by_cases hapos : 0 < a
  · calc
      a * inner ℝ v x + b * inner ℝ v y < a * t + b * t :=
        add_lt_add_of_lt_of_le
          (mul_lt_mul_of_pos_left hx' hapos)
          (mul_le_mul_of_nonneg_left hy'.le hb)
      _ = t := by rw [← add_mul, hab, one_mul]
  · have ha0 : a = 0 := by linarith
    have hb1 : b = 1 := by linarith
    simpa [ha0, hb1] using hy'

private lemma polyFit_ball_subset {F : Finset (Euc d)} {t : ℝ}
    (hF : ∀ v ∈ F, ‖v‖ = 1) :
    Metric.ball (0 : Euc d) t ⊆ facets F t := by
  intro x hx v hv
  have hx' : ‖x‖ < t := by
    simpa only [Metric.mem_ball, dist_zero_right] using hx
  calc
    inner ℝ v x ≤ ‖v‖ * ‖x‖ := real_inner_le_norm v x
    _ = ‖x‖ := by rw [hF v hv, one_mul]
    _ < t := hx'

private lemma polyFit_normals {ρ R : ℝ} (hR : 0 < R) (hr : ρ < R) :
    ∃ F : Finset (Euc d), (∀ v ∈ F, ‖v‖ = 1) ∧
      ∀ x : Euc d, ‖x‖ = R → ∃ v ∈ F, ρ < inner ℝ v x := by
  classical
  let N := {v : Euc d // ‖v‖ = 1}
  let O : N → Set (Euc d) := fun v => {x | ρ < inner ℝ (v : Euc d) x}
  have hO : ∀ v : N, IsOpen (O v) := by
    intro v
    exact isOpen_lt continuous_const (continuous_const.inner continuous_id)
  have hcover : Metric.sphere (0 : Euc d) R ⊆ ⋃ v : N, O v := by
    intro x hx
    have hxnorm : ‖x‖ = R := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hx
    let v : Euc d := R⁻¹ • x
    have hv : ‖v‖ = 1 := by
      dsimp [v]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), hxnorm]
      exact inv_mul_cancel₀ hR.ne'
    have hinner : inner ℝ v x = R := by
      calc
        inner ℝ v x = inner ℝ x v := real_inner_comm _ _
        _ = R⁻¹ * ‖x‖ ^ 2 := by
          simp only [v, inner_smul_right, real_inner_self_eq_norm_sq]
        _ = R := by
          rw [hxnorm]
          field_simp
    refine Set.mem_iUnion.mpr ⟨⟨v, hv⟩, ?_⟩
    change ρ < inner ℝ v x
    rw [hinner]
    exact hr
  obtain ⟨s, hs⟩ :=
    (isCompact_sphere (0 : Euc d) R).elim_finite_subcover O hO hcover
  let F : Finset (Euc d) := s.image (fun v : N => (v : Euc d))
  refine ⟨F, ?_, ?_⟩
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    exact w.property
  · intro x hx
    have hx' : x ∈ Metric.sphere (0 : Euc d) R := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hx
    have hm : x ∈ ⋃ v ∈ s, O v := hs hx'
    obtain ⟨v, hm⟩ := Set.mem_iUnion.mp hm
    obtain ⟨hv, hm⟩ := Set.mem_iUnion.mp hm
    refine ⟨(v : Euc d), ?_, hm⟩
    exact Finset.mem_image.mpr ⟨v, hv, rfl⟩

private lemma polyFit_subset_ball {F : Finset (Euc d)} {ρ R : ℝ}
    (hρ : 0 ≤ ρ) (hR : 0 < R)
    (hcover : ∀ x : Euc d, ‖x‖ = R → ∃ v ∈ F, ρ < inner ℝ v x) :
    facets F ρ ⊆ Metric.ball (0 : Euc d) R := by
  intro x hx
  change dist x 0 < R
  rw [dist_zero_right]
  by_contra hn
  have hRx : R ≤ ‖x‖ := le_of_not_gt hn
  have hxp : 0 < ‖x‖ := hR.trans_le hRx
  have ha : 0 ≤ R / ‖x‖ := div_nonneg hR.le (norm_nonneg x)
  have ha1 : R / ‖x‖ ≤ 1 := (div_le_one hxp).mpr hRx
  have hy : ‖(R / ‖x‖) • x‖ = R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
    exact div_mul_cancel₀ R hxp.ne'
  obtain ⟨v, hv, hvy⟩ := hcover _ hy
  rw [inner_smul_right] at hvy
  have hvx : inner ℝ v x < ρ := hx v hv
  have hle1 := mul_le_mul_of_nonneg_left hvx.le ha
  have hle2 := mul_le_mul_of_nonneg_right ha1 hρ
  nlinarith

private lemma polyFit_scale (F : Finset (Euc d)) {t c : ℝ} (hc : 0 < c) :
    dilateSet c (facets F t) = facets F (c * t) := by
  ext x
  change (∀ v ∈ F, inner ℝ v (c⁻¹ • x) < t) ↔
    ∀ v ∈ F, inner ℝ v x < c * t
  simp only [inner_smul_right]
  constructor
  · intro hx v hv
    have h := mul_lt_mul_of_pos_left (hx v hv) hc
    simpa only [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] using h
  · intro hx v hv
    have h := mul_lt_mul_of_pos_left (hx v hv) (inv_pos.mpr hc)
    simpa only [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using h

private lemma polyFit_dilate_ball {U : Set (Euc d)} {c R : ℝ}
    (hc : 0 < c) (hU : U ⊆ Metric.ball (0 : Euc d) R) :
    dilateSet c U ⊆ Metric.ball (0 : Euc d) (c * R) := by
  intro x hx
  have hy : c⁻¹ • x ∈ Metric.ball (0 : Euc d) R := hU hx
  have hy' : c⁻¹ * ‖x‖ < R := by
    simpa only [Metric.mem_ball, dist_zero_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)] using hy
  have hz := mul_lt_mul_of_pos_left hy' hc
  have hz' : ‖x‖ < c * R := by
    simpa only [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] using hz
  simpa only [Metric.mem_ball, dist_zero_right] using hz'

private lemma polyFit_scale_ge_one (hd : 1 ≤ d) {U : Set (Euc d)}
    (hU : IsFiniteVolOpen U) (hv : volume U ≤ 1) :
    1 ≤ unitScale U := by
  have hp : 0 < unitScale U := unitScale_pos hU
  have hvp : 0 < vol U := hU.vol_pos
  have hvr : vol U ≤ 1 := by
    simpa only [vol, ENNReal.toReal_one] using
      (ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) hv)
  by_contra hn
  have hlt : unitScale U < 1 := lt_of_not_ge hn
  have hpowle : ∀ n : ℕ, unitScale U ^ n ≤ 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ]
        calc
          unitScale U ^ n * unitScale U ≤ 1 * unitScale U :=
            mul_le_mul_of_nonneg_right ih hp.le
          _ ≤ 1 := by simpa using hlt.le
  have hpowlt : unitScale U ^ d < 1 := by
    cases d with
    | zero => omega
    | succ n =>
        rw [pow_succ]
        calc
          unitScale U ^ n * unitScale U ≤ 1 * unitScale U :=
            mul_le_mul_of_nonneg_right (hpowle n) hp.le
          _ < 1 := by simpa using hlt
  have hmul := mul_lt_mul_of_pos_right hpowlt hvp
  rw [unitScale_power hd hU, inv_mul_cancel₀ hvp.ne', one_mul] at hmul
  exact (not_lt_of_ge hvr) hmul

theorem poly_fit (hd : 2 ≤ d) {ρ : ℝ} (hρ : 0 < ρ)
    (hr : ρ < unitBallVol d ^ (-(1:ℝ)/d)) :
    ∃ (F : Finset (Euc d)) (t : ℝ), 0 < t ∧ (∀ v ∈ F, ‖v‖ = 1) ∧
      UnitDomain (facets F t) ∧ Convex ℝ (facets F t) ∧
      Bornology.IsBounded (facets F t) ∧ Metric.ball 0 ρ ⊆ facets F t := by
  classical
  have hd1 : 1 ≤ d := by omega
  let R : ℝ := unitBallVol d ^ (-(1 : ℝ) / d)
  have hR : 0 < R := hρ.trans hr
  obtain ⟨F, hF, hcover⟩ := polyFit_normals (d := d) hR hr
  let U : Set (Euc d) := facets F ρ
  have ho : IsOpen U := polyFit_facets_open F ρ
  have hbin : Metric.ball (0 : Euc d) ρ ⊆ U := polyFit_ball_subset hF
  have hbout : U ⊆ Metric.ball (0 : Euc d) R :=
    polyFit_subset_ball hρ.le hR hcover
  have hvol : volume U ≤ 1 := by
    calc
      volume U ≤ volume (normalizedBall d) := measure_mono hbout
      _ = 1 := (normalized_unit hd1).2
  have hballpos : 0 < volume (Metric.ball (0 : Euc d) ρ) := by
    have hs := admissible_dilate (unitBall_example d) hρ
    have hsub : dilateSet ρ (Metric.ball (0 : Euc d) 1) ⊆
        Metric.ball (0 : Euc d) ρ := by
      simpa only [mul_one] using
        (polyFit_dilate_ball hρ
          (Set.Subset.refl (Metric.ball (0 : Euc d) (1 : ℝ))))
    exact hs.2.1.trans_le (measure_mono hsub)
  have hU : IsFiniteVolOpen U :=
    ⟨ho, hballpos.trans_le (measure_mono hbin),
      lt_of_le_of_lt hvol (by simp)⟩
  let c : ℝ := unitScale U
  have hc : 0 < c := unitScale_pos hU
  have hc1 : 1 ≤ c := polyFit_scale_ge_one hd1 hU hvol
  have heq : unitCopy U = facets F (c * ρ) := by
    change dilateSet c (facets F ρ) = facets F (c * ρ)
    exact polyFit_scale F hc
  refine ⟨F, c * ρ, mul_pos hc hρ, hF, ?_,
    polyFit_facets_convex F (c * ρ), ?_, ?_⟩
  · rw [← heq]
    exact unitCopy_unit hd1 hU
  · rw [← heq]
    exact (Metric.isBounded_ball :
      Bornology.IsBounded (Metric.ball (0 : Euc d) (c * R))).subset
        (polyFit_dilate_ball hc hbout)
  · intro x hx v hv
    have hh : inner ℝ v x < ρ := hbin hx v hv
    have hρc : ρ ≤ c * ρ := by nlinarith
    exact hh.trans_le hρc

end DrumShape
