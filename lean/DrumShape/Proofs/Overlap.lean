-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.Radii
public import DrumShape.Proofs.Cut

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

theorem overlap_cut {R w a : ℝ} (hR : 0 < R) (hw : 0 < w)
    {U : Set (Euc d)} (ho : IsOpen U) (hv : volume U ≠ ⊤)
    {g : Euc d → ℝ} (hg : LipschitzWith 1 g) :
    ∃ c ∈ Ioc (a*R+w) ((a+1)*R+w),
      vol (U ∩ lowerCut g c w) + vol (U ∩ upperCut g c w) ≤
        vol U + 3*w*vol U/R := by
  let μ := volume.restrict U
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hv
  have hvol (s : Set (Euc d)) : vol (U ∩ s) = μ.real s := by
    change (volume (U ∩ s)).toReal = ((volume.restrict U) s).toReal
    rw [Measure.restrict_apply' ho.measurableSet, inter_comm U s]
  have htotal : vol U = μ.real univ := by
    simpa only [inter_univ] using hvol univ
  have hlen : (a+1)*R+w - (a*R+w) = R := by ring
  have hab : a*R+w < (a+1)*R+w := by linarith only [hlen, hR]
  have hgm : Measurable (fun x => g x - 2*w) :=
    hg.continuous.measurable.sub measurable_const
  obtain ⟨c, hc, hs⟩ := exists_strip_le (μ := μ) hgm
    (show 0 ≤ 3*w by positivity) hab
  rw [hlen] at hs
  refine ⟨c, hc, ?_⟩
  let L := lowerCut g c w
  let H := upperCut g c w
  have hH : MeasurableSet H := (upperCut_open hg c w).measurableSet
  have hinter : μ.real (L ∩ H) ≤ 3*w*μ.real univ/R := by
    refine le_trans ?_ hs
    refine measureReal_mono ?_ (measure_ne_top μ _)
    intro x hx
    change g x < c + 2*w ∧ c-w < g x at hx
    change g x - 2*w < c ∧ c ≤ g x - 2*w + 3*w
    constructor <;> linarith only [hx.1, hx.2]
  have heq : μ.real (L ∪ H) + μ.real (L ∩ H) = μ.real L + μ.real H :=
    measureReal_union_add_inter hH
  rw [hvol L, hvol H, htotal, ← heq]
  exact add_le_add (measureReal_mono (subset_univ _) (measure_ne_top μ _)) hinter

end DrumShape
