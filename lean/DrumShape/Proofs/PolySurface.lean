-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.PolyFit
public import DrumShape.Proofs.Layout

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

theorem area_times_radius (hd : 1 ≤ d) (hs : SphereArea d) :
    ballArea d * unitBallVol d ^ (-(1:ℝ)/d) = d := by
  have hu : 0 < unitBallVol d := (unitBall_example d).vol_pos
  have hn : (d:ℝ) ≠ 0 := by positivity
  have hp : (unitBallVol d ^ (-(1:ℝ)/d))^d = (unitBallVol d)⁻¹ := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hu.le,div_mul_cancel₀ _ hn,Real.rpow_neg_one]
  unfold ballArea normalizedBall
  rw [area_value hs (normal_radius_pos d),mul_assoc,← pow_succ,Nat.sub_add_cancel hd,
    hp,mul_assoc,mul_inv_cancel₀ hu.ne',mul_one]

theorem near_ball_layout (hd : 2 ≤ d) (hs : SphereArea d) (hpoly : PolytopeArea d)
    {C : ℝ} (hC : 0 < C) (hi : QuantitativeIso d C)
    {a w : ℝ} {O : Set (Euc d)} {i : Fin d}
    (hw : 1 ≤ w) (ha : 10*w < a) (hO : matchesCell O (halfModel i) a w)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (T : ℝ) (A L : ℝ → ℝ), ballArea d - δ < T ∧ T ≤ ballArea d + δ ∧
      Tendsto A atTop (𝓝 T) ∧ Tendsto L atTop (𝓝 (ballArea d + δ)) ∧
      ∀ᶠ R : ℝ in atTop, Layout i O a w R (A R) (L R) := by
  have hP := ballArea_pos (by omega) hs
  let ρ := (d:ℝ)/(ballArea d + δ)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hr : ρ < unitBallVol d ^ (-(1:ℝ)/d) := by
    apply (div_lt_iff₀ (add_pos hP hδ)).mpr
    have he := area_times_radius (by omega) hs
    linarith only [he,mul_pos (normal_radius_pos d) hδ]
  have hr' : (d:ℝ)/ρ = ballArea d + δ := by unfold ρ;field_simp
  obtain ⟨F,t,ht,hF,hV,hc,hb,hin⟩ := poly_fit hd hρ hr
  obtain ⟨σ,hσ,hper,hplanes⟩ := hpoly F t ht hF hb i
  have harea : ballArea d ≤ σ.real univ := by
    have hp : perimeter (facets F t) ≠ ⊤ := hper ▸ measure_ne_top σ univ
    have hvol : IsFiniteVolOpen (facets F t) := ⟨hV.1,by simp [hV.2],by simp [hV.2]⟩
    have he := hi _ hV.1.measurableSet hvol.2.1 hvol.2.2.ne hp
    rw [show vol (facets F t) = 1 by simp [vol,hV.2],Real.one_rpow,mul_one] at he
    rw [measureReal_def,hper]
    exact le_trans (le_mul_of_one_le_right hP.le (le_add_of_nonneg_right (by positivity))) he
  obtain ⟨ι,hι,u,q,hpatch,hsum⟩ := patch_selection hd hplanes hδ
  obtain ⟨A,L,hA,hL,hfit⟩ := patch_layouts hd hV hc hρ hin hpatch hw ha hO
  rw [hr'] at hL
  refine ⟨_,A,L,(sub_le_sub harea le_rfl).trans_lt hsum,?_,hA,hL,hfit⟩
  apply le_of_tendsto_of_tendsto hA hL
  filter_upwards [hfit,eventually_gt_atTop 0] with R h hr0
  exact h.area_le hr0 (by linarith)

end DrumShape
