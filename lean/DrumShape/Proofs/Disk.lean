-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.DiskContinuity
public import DrumShape.Proofs.DiskVariation
public import DrumShape.Proofs.DiskCount
public import DrumShape.Proofs.Polar
public import DrumShape.Proofs.ArcLimit
public import DrumShape.Proofs.CurveDecrease
public import DrumShape.Proofs.Bonnesen
public import DrumShape.Proofs.DiskShift
public import DrumShape.Proofs.DiskSpeed

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

theorem theorem_6_1 (hpolar : PolarFormula) (hbon : Bonnesen)
    (hvar : FirstLength) (hlen : RadialLength)
    {z f : ℕ → ℕ → ℝ} (hs : BesselSeries f) (hz : DiskZeroLaws z f)
    (hsep : DiskSeparation z)
    (B : BesselTable z) (hB : B.BergerLaw)
    (hcircle : CircularVariation) :
    DiskConclusion := by
  let s := (levels_from_series hs hz).toDiskLevels
  obtain ⟨hc,hr⟩ := B.disk_jets (levels_from_series hs hz) hz.radial hsep hB
  obtain ⟨h10,h11⟩ := tenth_mode (levels_from_series hs hz) hz.radial hsep
  have hrad : ∀ᶠ t : ℝ in 𝓝 0, |t| < 1 := by
    simpa only [Real.dist_eq, sub_zero, Metric.mem_ball] using
      (show ∀ᶠ t : ℝ in 𝓝 0, t ∈ Metric.ball 0 1 from Metric.ball_mem_nhds _ zero_lt_one)
  have ha := hrad.mono (fun t ht => disk_area hpolar t ht)
  refine ⟨disk_area hpolar, disk_curvature, ⟨s.quadratic, s.quadratic_bound, hc⟩,
    ⟨h10.trans_lt s.hf.2,h11⟩,?_⟩
  intro γ hγ E hE
  have hpos := (s.signs hγ (h10.symm.trans_lt hE.1)).2
  obtain ⟨v,hrate,hvel⟩ := disk_speed hcircle hr γ hγ E hE
  have hgain := cubic_remainder (f := fun t => riesz (disk t) γ E - riesz (ball 2) γ E)
    hpos (hr γ hγ E hE)
  have hsign := cubic_remainder (f := fun t => -v t) (mul_pos (by norm_num : (0:ℝ)<16) hpos) hvel
  have hg := flow_gap (convex_stable hbon) (length_decreases hvar) ha (initial_length hlen) hE
  have hgap := ((disk_spectral_continuity 10).eventually (gt_mem_nhds hE.1)).and
    ((disk_spectral_continuity 11).eventually (lt_mem_nhds hE.2))
  filter_upwards [hrate,hgain,hsign,hgap.filter_mono nhdsWithin_le_nhds,
    hg.filter_mono nhdsWithin_le_nhds] with t ht hgt hst hgap' hflow
  exact ⟨sub_pos.mp hgt, ⟨v t,ht,neg_pos.mp hst⟩,hgap',hflow⟩

end DrumShape
