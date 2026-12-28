-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.Fill

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

theorem approximate_sequence (hd : 2 ≤ d) (hS : EuclideanArea d)
    (hm : MeansLowerOne d) (hco : SmoothCoarea d)
    (E : ℕ → ℝ) (U : ℕ → Set (Euc d)) (ht : Tendsto E atTop atTop)
    (he : ∀ i, 0 < E i) (hu : ∀ i, UnitDomain (U i)) {M : ℝ}
    (hM : ∀ i, energyCost (excess 1) (E i) (U i) ≤ M) :
    ∃ V : ℕ → Set (Euc d), (∀ i, UnitDomain (V i)) ∧
      (∃ p : ℝ, ∀ i, perimeter (V i) ≤ ENNReal.ofReal p) ∧
      Tendsto (fun i => volume (symmDiff (U i) (V i))) atTop (𝓝 0) := by
  obtain ⟨K,hK,happrox⟩ := inner_approximation hd hm hco (M := M)
  have hget (i : ℕ) : ∃ V : Set (Euc d), UnitDomain V ∧
      perimeter V ≤ ENNReal.ofReal (K+ballArea d) ∧
      vol (symmDiff (U i) V) ≤ 2*(K / Real.sqrt (E i)) := by
    obtain ⟨A,ha,hb,hs,hp,herr⟩ := happrox _ (he i) _ (hu i) (hM i)
    obtain ⟨V,hv,hpv,hev⟩ := fill_unit (by omega) hS (hu i) ha hb hs
    refine ⟨V,hv,?_,hev.trans (by gcongr)⟩
    rw [ENNReal.ofReal_add hK.le (show 0 ≤ ballArea d from ENNReal.toReal_nonneg)]
    exact hpv.trans (add_le_add hp le_rfl)
  choose V hv hp he' using hget
  refine ⟨V,hv,⟨_,hp⟩,?_⟩
  have hs := Real.tendsto_sqrt_atTop.comp ht
  have herr : Tendsto (fun i => 2*(K / Real.sqrt (E i))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := K) |>.div_atTop hs).const_mul (2:ℝ)
  have hb : Tendsto (fun i => ENNReal.ofReal (2*(K / Real.sqrt (E i)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp herr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun _ => bot_le) ?_
  intro i
  have hf := symm_finite ((hu i).2.trans_ne ENNReal.one_ne_top) ((hv i).2.trans_ne ENNReal.one_ne_top)
  exact (ENNReal.le_ofReal_iff_toReal_le hf (by positivity)).mpr (he' i)

theorem localLimit_transfer {U V : ℕ → Set (Euc d)} {A : Set (Euc d)}
    (y : ℕ → Euc d) (h : Tendsto (fun i => volume (symmDiff (U i) (V i))) atTop (𝓝 0))
    (hv : localLimit (fun i => translateSet (V i) (y i)) A) :
    localLimit (fun i => translateSet (U i) (y i)) A := by
  intro r hr
  have hl := h.add (hv r hr)
  rw [zero_add] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun _ => bot_le) ?_
  intro i
  let B := Metric.ball (0:Euc d) r
  have hs : symmDiff (translateSet (U i) (y i)) A ∩ B ⊆
      translateSet (symmDiff (U i) (V i)) (y i) ∪
        (symmDiff (translateSet (V i) (y i)) A ∩ B) := by
    intro x
    simp only [translateSet,mem_inter_iff,mem_union,mem_ofPred_eq,Set.mem_symmDiff]
    tauto
  have hu := (measure_mono hs (μ := volume)).trans (measure_union_le _ _)
  rw [measure_translate] at hu
  exact hu

theorem extract_profiles (hd : 2 ≤ d) (hS : EuclideanArea d)
    (hm : MeansLowerOne d) (hco : SmoothCoarea d)
    (hBV : BVConcentration d) : ProfileExtraction d := by
  intro E U ht he hu hM η hη
  obtain ⟨M,hb⟩ := hM
  obtain ⟨V,hv,hp,hs⟩ := approximate_sequence hd hS hm hco E U ht he hu hb
  obtain ⟨n,hn,k,hk,y,A,hy,hA,hv'⟩ := hBV V hv hp η hη
  refine ⟨n,hn,k,hk,y,A,hy,?_,hv'⟩
  intro j
  obtain ⟨ha,hvol,hper,hloc⟩ := hA j
  exact ⟨ha,hvol,hper,localLimit_transfer (U := U ∘ n) (V := V ∘ n)
    (fun i => -y i j) (hs.comp hn.tendsto_atTop) hloc⟩

end DrumShape
