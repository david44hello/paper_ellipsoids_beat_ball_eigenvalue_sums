-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.Cut

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

variable {U V W : Set (Euc d)} {E σ r w : ℝ}

theorem cut_riesz (hd : 1 ≤ d) (hp : SpectralProjection d) (hI : IMS d)
    (hL : SpectralLayers d) (hu : IsOpen U) (hv : volume U ≠ ⊤)
    {g : Euc d → ℝ} (hg : LipschitzWith 1 g) (c : ℝ) (hw : 0 < w)
    (hE : 0 < E) (hσ : 0 ≤ σ) :
    riesz U σ E ≤ riesz (U ∩ lowerCut g c w) σ (E + jump w) +
      riesz (U ∩ upperCut g c w) σ (E + jump w) := by
  by_cases he : U = ∅
  · simp [he,riesz,rieszMean,dirichletCount]
  have hf : IsFiniteVolOpen U := ⟨hu,hu.measure_pos volume
    (ne_empty_iff_nonempty.mp he),hv.lt_top⟩
  rcases hσ.eq_or_lt with h|h
  · subst σ
    simp only [riesz,ite_true]
    exact_mod_cast split_count hd hp hI hf hg c hw hE
  have hT : E < E + jump w := lt_add_of_pos_right _ (by unfold jump;positivity)
  have hfin (S : Set (Euc d)) : volume (U ∩ S) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_left hv
  obtain ⟨h1,e1⟩ := hL U hu hv _ _ h hE
  obtain ⟨h2,e2⟩ := hL _ (hu.inter (lowerCut_open hg c w)) (hfin _) _ _ h (hE.trans hT)
  obtain ⟨h3,e3⟩ := hL _ (hu.inter (upperCut_open hg c w)) (hfin _) _ _ h (hE.trans hT)
  have hs : Ioo (0:ℝ) E ⊆ Ioo (0:ℝ) (E+jump w) := Ioo_subset_Ioo le_rfl hT.le
  rw [e1,e2,e3,← integral_add' h2 h3]
  apply le_trans _ (setIntegral_mono_set (h2.add h3) ?_ (Eventually.of_forall fun _ hx => hs hx))
  · refine setIntegral_mono_on h1 ((h2.add h3).mono_set hs) measurableSet_Ioo ?_
    intro t ht
    have ht0 : 0 < t := ht.1
    have hcount := split_count hd hp hI hf hg c hw (sub_pos.mpr ht.2)
    rw [show E-t+jump w = E+jump w-t by ring] at hcount
    simp only [Pi.add_apply,layers,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast hcount
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht0 : 0 < t := ht.1
  simp only [Pi.add_apply,layers,Pi.zero_apply]
  positivity

end DrumShape
