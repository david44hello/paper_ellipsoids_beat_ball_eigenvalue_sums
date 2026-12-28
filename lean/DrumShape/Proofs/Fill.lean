-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.LevelSet

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

variable {U V W : Set (Euc d)}

theorem union_perimeter (hv : Bornology.IsBounded V) (hw : Bornology.IsBounded W)
    (hm : MeasurableSet W) (hdj : Disjoint V W) :
    perimeter (V ∪ W) ≤ perimeter V + perimeter W := by
  unfold perimeter
  refine iSup_le fun f => ?_
  have hf := f.property.1.continuous_fderiv one_ne_zero
  have hc : Continuous (divergence f.val) := by
    unfold divergence
    refine continuous_finsetSum _ fun i _ => ?_
    exact (EuclideanSpace.proj i).continuous.comp (hf.clm_apply continuous_const)
  have hi (A : Set (Euc d)) (h : Bornology.IsBounded A) : IntegrableOn (divergence f.val) A :=
    (hc.continuousOn.integrableOn_compact h.isCompact_closure).mono_set subset_closure
  rw [setIntegral_union hdj hm (hi _ hv) (hi _ hw)]
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)
  · exact le_iSup_of_le f le_rfl
  · exact le_iSup_of_le f le_rfl

theorem distant_ball (hd : 1 ≤ d) (hv : Bornology.IsBounded V) (r : ℝ) :
    ∃ y : Euc d, Disjoint V (Metric.ball y r) := by
  letI : NeZero d := ⟨by omega⟩
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hv
  obtain ⟨y,hy⟩ := exists_norm_eq (Euc d) (show 0 ≤ |R|+|r|+1 by positivity)
  refine ⟨y,Set.disjoint_left.mpr fun x hx hxy => ?_⟩
  have h1 := Metric.mem_closedBall.mp (hR hx)
  have h2 := Metric.mem_ball.mp hxy
  have hh := dist_triangle y x 0
  rw [dist_zero_right,dist_comm y x,hy] at hh
  linarith [le_abs_self R,le_abs_self r]

theorem fill_unit (hd : 1 ≤ d) (hS : EuclideanArea d) (hu : UnitDomain U)
    (ho : IsOpen V) (hb : Bornology.IsBounded V) (hv : V ⊆ U) :
    ∃ W, UnitDomain W ∧ perimeter W ≤ perimeter V + ENNReal.ofReal (ballArea d) ∧
      vol (symmDiff U W) ≤ 2*vol (U \ V) := by
  let S := U \ V
  let r := volRadius S
  have hvf : volume V ≠ ⊤ := hb.measure_lt_top.ne
  have hs1 : volume S ≤ 1 := (measure_mono Set.sdiff_subset).trans_eq hu.2
  have hsf := (hs1.trans_lt ENNReal.one_lt_top).ne
  have hω : 0 < unitBallVol d := (unitBall_example d).vol_pos
  have hr0 : 0 ≤ r := Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg hω.le) _
  have hr : r ≤ unitBallVol d ^ (-(1:ℝ)/d) := by
    have h1 : vol S ≤ 1 := by simpa [vol] using ENNReal.toReal_mono ENNReal.one_ne_top hs1
    have h2 : 0 ≤ vol S := ENNReal.toReal_nonneg
    unfold r volRadius
    rw [neg_div,Real.rpow_neg hω.le,← Real.inv_rpow hω.le,← one_div]
    exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right h1 hω.le) (by positivity)
  obtain ⟨y,hy⟩ := distant_ball hd hb r
  let B := Metric.ball y r
  have he : B = translateSet (equalVolBall S) y := by
    ext x
    change dist x y < r ↔ dist (x-y) 0 < r
    rw [dist_zero_right,dist_eq_norm]
  have hB : volume B = volume S := by rw [he,measure_translate,equalBall_volume hd hsf]
  have hBP : perimeter B ≤ ENNReal.ofReal (ballArea d) := by
    rcases hr0.eq_or_lt with hh | hh
    · have he0 : B = ∅ := by unfold B;rw [← hh];simp
      simp [he0,perimeter]
    · unfold B
      rw [hS y r hh]
      unfold ballArea normalizedBall
      rw [area_value (hS 0) (normal_radius_pos d)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hr0 hr _) (by positivity))
  have hup : volume (V ∪ B) = 1 := by
    rw [measure_union hy Metric.isOpen_ball.measurableSet,hB]
    unfold S
    rw [measure_sdiff hv ho.measurableSet.nullMeasurableSet hvf,
      add_tsub_cancel_of_le (measure_mono hv),hu.2]
  refine ⟨V ∪ B,⟨ho.union Metric.isOpen_ball,hup⟩,?_,?_⟩
  · exact (union_perimeter hb Metric.isBounded_ball Metric.isOpen_ball.measurableSet hy).trans
      (add_le_add le_rfl hBP)
  have hsub : symmDiff U (V ∪ B) ⊆ S ∪ B := by
    intro x hx
    rcases hx with ⟨hu',hne⟩ | ⟨hvb,hn⟩
    · exact Or.inl ⟨hu',fun hh => hne (Or.inl hh)⟩
    · exact Or.inr (hvb.resolve_left (fun hh => hn (hv hh)))
  have hf := (measure_union_le S B (μ := volume)).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hsf.lt_top,hB.trans_lt hsf.lt_top⟩)
  have h1 := (measureReal_mono hsub hf.ne).trans (measureReal_union_le _ _)
  have he' : volume.real B = volume.real S := congrArg ENNReal.toReal hB
  rw [he',← two_mul] at h1
  exact h1

end DrumShape
