-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.Family

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

theorem local_ratio (hd : 1 ≤ d) {σ E : ℝ} (hs : 0 ≤ σ) (he : 0 < E)
    {V : Set (Euc d)} {f : Family} (h : Admissible f V ∨ V = ∅) :
    riesz V σ E ≤ bestRatio d f σ * weylConst σ d * E^((d:ℝ)/2+σ) * vol V := by
  rcases h with hV | rfl
  · have hr := Real.sqrt_pos.mpr he
    have hW := family_dilate hV hr
    have hratio : normalizedRiesz (dilateSet (Real.sqrt E) V) σ ≤ bestRatio d f σ :=
      le_csSup (ratio_bounded hd f hs) ⟨_,hW,rfl⟩
    unfold normalizedRiesz at hratio
    rw [div_le_iff₀ (mul_pos (weylConst_pos hs d) hW.1.vol_pos)] at hratio
    have hscale : riesz V σ E = E ^ σ * riesz (dilateSet (Real.sqrt E) V) σ 1 := by
      rcases hs.eq_or_lt with h0 | hpos
      · subst σ
        simp only [riesz,ite_true,Real.rpow_zero,one_mul,dirichletCount_dilateSet hr,
          Real.sq_sqrt he.le,mul_one]
      · simpa only [Real.sq_sqrt he.le] using scaling_riesz hr hpos V
    rw [hscale]
    refine (mul_le_mul_of_nonneg_left hratio (Real.rpow_nonneg he.le σ)).trans (le_of_eq ?_)
    rw [vol_dilateSet hr,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast he.le,
      show (1:ℝ)/2*d = (d:ℝ)/2 by ring,Real.rpow_add he]
    ring
  · simp [riesz,rieszMean,dirichletCount,vol]

end DrumShape
