-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.SmallProfiles

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

variable {V A U : Set (Euc d)} {δ : ℝ}

theorem measure_translate (V : Set (Euc d)) (y : Euc d) :
    volume (translateSet V y) = volume V := by
  unfold translateSet
  simp only [sub_eq_add_neg]
  exact measure_preimage_add_right volume (-y) V

theorem equalBall_volume (hd : 1 ≤ d) (hV : volume V ≠ ⊤) :
    volume (equalVolBall V) = volume V := by
  have hω : 0 < unitBallVol d := (unitBall_example d).vol_pos
  by_cases h : volume V = 0
  · have hp : 0 < 1/(d:ℝ) := by positivity
    unfold equalVolBall volRadius vol
    rw [h,ENNReal.toReal_zero,zero_div,Real.zero_rpow hp.ne']
    simp
  have hv : 0 < vol V := ENNReal.toReal_pos h hV
  have hr : 0 < volRadius V := Real.rpow_pos_of_pos (div_pos hv hω) _
  have hr' : volRadius V ^ d = vol V / unitBallVol d := by
    unfold volRadius
    rw [← Real.rpow_mul_natCast (div_pos hv hω).le,
      div_mul_cancel₀ _ (show (d:ℝ) ≠ 0 by positivity),Real.rpow_one]
  unfold equalVolBall
  have hw : volume (Metric.ball (0:Euc d) 1) = ENNReal.ofReal (unitBallVol d) :=
    (ENNReal.ofReal_toReal (unitBall_example d).2.2.ne).symm
  rw [Measure.addHaar_ball_of_pos volume _ hr,finrank_euclideanSpace_fin,hr',hw,
    ← ENNReal.ofReal_mul (by positivity),div_mul_cancel₀ _ hω.ne']
  exact ENNReal.ofReal_toReal hV

theorem equalBall_subset (hv : volume V ≤ 1) : equalVolBall V ⊆ normalizedBall d := by
  have hp : 0 < unitBallVol d := (unitBall_example d).vol_pos
  have h1 : vol V ≤ 1 := by simpa [vol] using ENNReal.toReal_mono ENNReal.one_ne_top hv
  apply Metric.ball_subset_ball
  unfold volRadius
  rw [neg_div,Real.rpow_neg hp.le]
  have h0 : 0 ≤ vol V := ENNReal.toReal_nonneg
  calc
    _ ≤ (1/unitBallVol d) ^ (1/(d:ℝ)) :=
      Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right h1 hp.le) (by positivity)
    _ = _ := by rw [one_div,Real.inv_rpow hp.le]

theorem symm_volume (hA : MeasurableSet A) (hV : MeasurableSet V)
    (hfa : volume A ≠ ⊤) (hfv : volume V ≠ ⊤) :
    vol (symmDiff A V) = vol A + vol V - 2*vol (A ∩ V) := by
  change volume.real (symmDiff A V) = volume.real A + volume.real V - 2*volume.real (A ∩ V)
  rw [measureReal_symmDiff_eq hA hV hfa hfv]
  have h1 := measureReal_sdiff_add_inter hV hfa
  have h2 := measureReal_sdiff_add_inter hA hfv
  rw [Set.inter_comm V A] at h2
  linarith

theorem symm_finite (ha : volume A ≠ ⊤) (hv : volume V ≠ ⊤) :
    volume (symmDiff A V) ≠ ⊤ := by
  have hs : symmDiff A V ⊆ A ∪ V := by
    intro x hx
    exact hx.imp (fun h => h.1) (fun h => h.1)
  exact ne_of_lt ((measure_mono hs).trans_lt ((measure_union_le _ _).trans_lt
    (ENNReal.add_lt_top.mpr ⟨ha.lt_top,hv.lt_top⟩)))

def Far (δ : ℝ) (U : Set (Euc d)) : Prop :=
  ∀ y, δ ≤ vol (symmDiff U (translateSet (normalizedBall d) y))

theorem Far.translate (h : Far δ U) (z : Euc d) : Far δ (translateSet U z) := by
  intro y
  have he : symmDiff (translateSet U z) (translateSet (normalizedBall d) y) =
      translateSet (symmDiff U (translateSet (normalizedBall d) (y-z))) z := by
    ext x
    simp only [translateSet,mem_ofPred_eq,Set.mem_symmDiff]
    rw [show x-z-(y-z)=x-y by abel]
  rw [he,vol_translateSet]
  exact h (y-z)

theorem unitCopy_far (hd : 1 ≤ d) (hU : IsFiniteVolOpen U) (ha : δ ≤ asymmetry U) :
    Far δ (unitCopy U) := by
  intro y
  let r := unitScale U
  let z := r⁻¹ • y
  have hp : 0 < r := unitScale_pos hU
  have hid : symmDiff (unitCopy U) (translateSet (normalizedBall d) y) =
      dilateSet r (symmDiff U (translateSet (equalVolBall U) z)) := by
    rw [← ball_normalization hU]
    ext x
    simp only [unitCopy,translateSet,dilateSet,mem_ofPred_eq,Set.mem_symmDiff,smul_sub,r,z]
  have hb : volume (translateSet (equalVolBall U) z) ≠ ⊤ := by
    rw [measure_translate,equalBall_volume hd hU.2.2.ne]
    exact hU.2.2.ne
  have hlim : vol (symmDiff U (translateSet (equalVolBall U) z)) ≥
      (distanceToBall U (equalVolBall U)).toReal :=
    ENNReal.toReal_mono (symm_finite hU.2.2.ne hb) (iInf_le _ z)
  rw [hid,vol_dilateSet hp,unitScale_power hd hU,inv_mul_eq_div]
  exact ha.trans (div_le_div_of_nonneg_right hlim hU.vol_pos.le)

theorem inherited_gap (hd : 1 ≤ d) (hA : MeasurableSet A) (hv : volume A ≤ 1)
    {F : ℕ → Set (Euc d)} (hu : ∀ i, UnitDomain (F i)) (hf : ∀ i, Far δ (F i))
    (hl : localLimit F A) :
    δ - 2*(1-vol A) ≤ vol A * asymmetry A := by
  have hfin := (hv.trans_lt ENNReal.one_lt_top).ne
  have hunit := normalized_unit hd
  have hbound (y : Euc d) :
      δ - 2*(1-vol A) ≤ vol (symmDiff A (translateSet (equalVolBall A) y)) := by
    let B := translateSet (normalizedBall d) y
    let D := translateSet (equalVolBall A) y
    have hD : D ⊆ B := fun _ hx => equalBall_subset hv hx
    have hB : volume B = 1 := (measure_translate _ _).trans hunit.2
    have hDvol : volume D = volume A := (measure_translate _ _).trans (equalBall_volume hd hfin)
    have hBm : MeasurableSet B := hunit.1.measurableSet.preimage (measurable_id.sub measurable_const)
    have hDm : MeasurableSet D := Metric.isOpen_ball.measurableSet.preimage
      (measurable_id.sub measurable_const)
    have hBf := hB.trans_ne ENNReal.one_ne_top
    have hDf := hDvol.trans_ne hfin
    have hB1 : vol B = 1 := by simp [vol,hB]
    have hDA : vol D = vol A := congrArg ENNReal.toReal hDvol
    have hDI : vol (A ∩ D) ≤ vol (A ∩ B) :=
      measureReal_mono (Set.inter_subset_inter_right _ hD)
        (ne_of_lt ((measure_mono inter_subset_right).trans_lt hBf.lt_top))
    have hdim : ∀ i, δ ≤ 2 - 2*vol (F i ∩ B) := by
      intro i
      have h := hf i y
      change δ ≤ vol (symmDiff (F i) B) at h
      rw [symm_volume (hu i).1.measurableSet hBm ((hu i).2.trans_ne ENNReal.one_ne_top) hBf,
        show vol (F i) = 1 by simp [vol,(hu i).2], hB1] at h
      linarith
    obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
      (show Bornology.IsBounded B by
        have ht : B = Metric.ball y (unitBallVol d ^ (-(1:ℝ)/d)) := by
          ext x
          change x-y ∈ Metric.ball (0:Euc d) _ ↔ x ∈ Metric.ball y _
          rw [Metric.mem_ball,Metric.mem_ball,dist_zero_right,dist_eq_norm]
        rw [ht]; exact Metric.isBounded_ball)
    let S := |R|+1
    have hs : B ⊆ Metric.ball 0 S :=
      hR.trans (Metric.closedBall_subset_ball (by unfold S; linarith [le_abs_self R]))
    let err := fun i => symmDiff (F i) A ∩ Metric.ball 0 S
    have herr : Tendsto (fun i => vol (err i)) atTop (𝓝 0) := by
      simpa only [ENNReal.toReal_zero,vol,err,Function.comp_def] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hl S (by unfold S;positivity))
    have hle : ∀ i, vol (A ∩ B) ≤ vol (F i ∩ B) + vol (err i) := by
      intro i
      have hx : A ∩ B ⊆ (F i ∩ B) ∪ err i := by
        rintro x ⟨h1,h2⟩
        by_cases h3 : x ∈ F i
        · exact Or.inl ⟨h3,h2⟩
        · exact Or.inr ⟨Or.inr ⟨h1,h3⟩,hs h2⟩
      have hm : volume ((F i ∩ B) ∪ err i) ≠ ⊤ := by
        apply ne_of_lt
        refine (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨?_,?_⟩)
        · exact (measure_mono inter_subset_right).trans_lt hBf.lt_top
        · exact (measure_mono inter_subset_right).trans_lt measure_ball_lt_top
      exact (measureReal_mono hx hm).trans (measureReal_union_le _ _)
    have hmax : vol (A ∩ B) - (1 - δ/2) ≤ 0 :=
      ge_of_tendsto herr (Eventually.of_forall fun i => by linarith [hle i,hdim i])
    rw [symm_volume hA hDm hfin hDf,hDA]
    linarith
  have hp : volume (translateSet (equalVolBall A) 0) ≠ ⊤ :=
    (measure_translate _ _).trans_ne ((equalBall_volume hd hfin).trans_ne hfin)
  have hi : distanceToBall A (equalVolBall A) ≠ ⊤ :=
    ne_of_lt ((iInf_le _ 0).trans_lt (symm_finite hfin hp).lt_top)
  have hmin : δ - 2*(1-vol A) ≤ (distanceToBall A (equalVolBall A)).toReal := by
    rw [← ENNReal.ofReal_le_iff_le_toReal hi]
    exact le_iInf fun y => ((ENNReal.ofReal_le_iff_le_toReal (symm_finite hfin
      ((measure_translate _ _).trans_ne ((equalBall_volume hd hfin).trans_ne hfin)))).mpr (hbound y))
  by_cases hpv : vol A = 0
  · have h0 : volume A = 0 := (ENNReal.toReal_eq_zero_iff _).mp hpv |>.resolve_right hfin
    have hsmall := measure_union_le A (translateSet (equalVolBall A) 0) (μ := volume)
    rw [measure_translate,equalBall_volume hd hfin,h0,zero_add] at hsmall
    have hz : volume (symmDiff A (translateSet (equalVolBall A) 0)) = 0 :=
      nonpos_iff_eq_zero.mp ((measure_mono (show symmDiff A (translateSet (equalVolBall A) 0) ⊆
        A ∪ translateSet (equalVolBall A) 0 from fun _ h => h.imp (·.1) (·.1))).trans hsmall)
    have hh := hbound 0
    rw [show vol (symmDiff A (translateSet (equalVolBall A) 0)) = 0 from by simp [vol,hz]] at hh
    rw [hpv,zero_mul]
    simpa only [hpv] using hh
  unfold asymmetry
  rw [mul_div_cancel₀ _ hpv]
  exact hmin

end DrumShape
