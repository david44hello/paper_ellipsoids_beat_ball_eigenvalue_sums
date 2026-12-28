-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.Pack
public import DrumShape.Proofs.OrderControl
public import DrumShape.Proofs.Endpoint

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

variable {U V : Set (Euc d)} {σ E M : ℝ}

theorem turned_volume (A : Euc d ≃ₗᵢ[ℝ] Euc d) (z : Euc d) {a : ℝ} (ha : 0 < a) :
    vol (turned A z a) = (2*a)^d := by
  rw [← cube_volume z ha]
  exact congrArg ENNReal.toReal (A.measurePreserving.measure_preimage_emb
    A.toMeasurableEquiv.measurableEmbedding _)

theorem riesz_domain (hd : 1 ≤ d) (hU : IsOpen U) (hV : IsFiniteVolOpen V)
    (h : U ⊆ V) (hσ : 0 ≤ σ) (E : ℝ) :
    riesz U σ E ≤ riesz V σ E := by
  by_cases he : U = ∅
  · subst U
    rw [show riesz (∅ : Set (Euc d)) σ E = 0 by simp [riesz,rieszMean,dirichletCount]]
    rcases hσ.eq_or_lt with hh|hh
    · subst σ; simp [riesz]
    rw [riesz_finite hd hV hh]
    exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (le_max_right _ _) _
  have ha := ne_empty_iff_nonempty.mp he
  have hu : IsFiniteVolOpen U :=
    ⟨hU,hU.measure_pos volume ha,(measure_mono h).trans_lt hV.2.2⟩
  have hanti := dirichletEig0_anti_domain hd hU ha h
  have hc : dirichletCount U E ≤ dirichletCount V E := by
    by_cases h0 : dirichletCount U E = 0
    · simp [h0]
    have hp : 1 ≤ dirichletCount U E := by omega
    apply (le_dirichletCount_iff_eig_le hd hV hp).mpr
    exact (hanti _).trans ((le_dirichletCount_iff_eig_le hd hu hp).mp le_rfl)
  rcases hσ.eq_or_lt with hh|hh
  · subst σ; simpa [riesz] using hc
  rw [riesz_finite hd hu hh,riesz_finite hd hV hh]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hc)
    (fun _ _ _ => Real.rpow_nonneg (le_max_right _ _) _)) ?_
  exact Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (le_max_right _ _)
    (max_le_max (sub_le_sub_left (hanti i) _) le_rfl) hh.le

theorem local_lift (hl : LiftIdentity d) (hu : IsFiniteVolOpen U) (hs : 0 ≤ σ)
    (he : 0 < E) (hc : ∀ t : ℝ, 0 < t → t ≤ E → -M ≤ energyDeficit U 0 t) :
    riesz U σ E ≤ weylConst σ d * E^((d:ℝ)/2+σ) * vol U + E^σ*M := by
  rcases hs.eq_or_lt with h|h
  · subst σ
    have hh := hc E he le_rfl
    unfold energyDeficit at hh
    rw [Real.rpow_zero]
    linarith only [hh]
  have hr := Real.sqrt_pos.mpr he
  let V := dilateSet (Real.sqrt E) U
  obtain ⟨hi,heq⟩ := excess_mix hl (admissible_dilate hu hr) h
  obtain ⟨hw,hval⟩ := weight_integral h
  have hh : -M ≤ excess σ V := by
    unfold V
    rw [heq]
    calc
      -M = σ * ∫ t in Ioo (0:ℝ) 1, weight σ t * (-M) := by
        rw [integral_mul_const,hval]; field_simp
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (hw.mul_const _) hi
          measurableSet_Ioo ?_) h.le
        intro t ht
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
        have hc' := hc (E*t) (mul_pos he ht.1) (mul_le_of_le_one_right he.le ht.2.le)
        unfold energyDeficit at hc' ⊢
        simp only [add_zero,riesz,ite_true,Real.mul_rpow he.le ht.1.le] at hc' ⊢
        rw [dirichletCount_dilateSet hr,Real.sq_sqrt he.le,vol_dilateSet hr,Real.sqrt_eq_rpow,
          ← Real.rpow_mul_natCast he.le,show (1:ℝ)/2*d = (d:ℝ)/2 by ring]
        linarith only [hc']
  have hb := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg he.le σ)
  unfold V at hb
  rw [← scaling_excess he h] at hb
  linarith only [hb]

theorem polya_piece (hd : 1 ≤ d) (hp : CubePolya d) (hl : LiftIdentity d)
    (hs : 0 ≤ σ) (he : 0 < E) (hU : IsOpen U) {A : Euc d ≃ₗᵢ[ℝ] Euc d} {z : Euc d}
    {a : ℝ} (ha : 0 < a) (h : U ⊆ turned A z a) :
    riesz U σ E ≤ weylConst σ d * E^((d:ℝ)/2+σ) * (2*a)^d := by
  have ho : IsOpen (cubeAt z a) := by
    rw [cube_eq_box z ha]
    exact (box_open d a).preimage (show Continuous (fun x : Euc d => x-z) by fun_prop)
  have hf : volume (turned A z a) = volume (cubeAt z a) :=
    A.measurePreserving.measure_preimage_emb A.toMeasurableEquiv.measurableEmbedding _
  have hv : IsFiniteVolOpen (turned A z a) :=
    ⟨ho.preimage A.continuous,by rw [hf]; exact ho.measure_pos volume ⟨z,by simp [cubeAt,ha]⟩,
      by rw [hf]; exact (cube_finite z a).2.lt_top⟩
  refine (riesz_domain hd hU hv h hs E).trans ?_
  simpa only [mul_zero,add_zero,turned_volume A z ha] using
    local_lift (M := 0) hl hv hs he (fun t ht _ => by simpa only [neg_zero] using hp A z a ha t ht)

end DrumShape
