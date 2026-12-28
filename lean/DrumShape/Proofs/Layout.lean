-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.FlatPatches
public import DrumShape.Proofs.BandArea

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

variable {ρ R S B a w : ℝ} {V O : Set (Euc d)} {i : Fin d}

theorem dilate_convex (hc : Convex ℝ V) (S : ℝ) : Convex ℝ (dilateSet S V) := by
  intro x hx y hy p q hp hq hsum
  change S⁻¹ • (p • x + q • y) ∈ V
  rw [smul_add,smul_comm S⁻¹ p,smul_comm S⁻¹ q]
  exact hc hx hy hp hq hsum

theorem strip_dilate (hd : 2 ≤ d) (hv : UnitDomain V) (hc : Convex ℝ V)
    (hρ : 0 < ρ) (hi : Metric.ball 0 ρ ⊆ V) (hS : 0 < S) :
    StripLaw (dilateSet S V) ((d:ℝ)/ρ * S^(d-1)) := by
  intro t ht
  have hsub : Metric.ball 0 (S*ρ) ⊆ dilateSet S V := by
    intro x hx
    apply hi
    rw [Metric.mem_ball,dist_zero_right] at hx ⊢
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hS).le,inv_mul_eq_div,div_lt_iff₀ hS]
    exact hx.trans_eq (mul_comm _ _)
  obtain ⟨ho,hf⟩ := dilated_unit hv hS
  refine (innerBand_volume hd ho (dilate_convex hc S) (hf.trans_lt ENNReal.ofReal_lt_top).ne
    (mul_pos hS hρ) hsub ht).trans_eq ?_
  rw [vol_dilateSet hS,show vol V = 1 by simp [vol,hv.2],mul_one,
    show S^d = S^(d-1)*S by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]]
  field_simp

/-- A placement with prescribed normalized covered area A and a
normalized upper bound L for the boundary strip volume per unit width. -/
def Layout (i : Fin d) (O : Set (Euc d)) (a w R A L : ℝ) :=
  ∃ (ι : Type) (_ : Fintype ι) (u : ι → Site d) (V : Set (Euc d)),
    IsOpen V ∧ volume V ≠ ⊤ ∧ Sites V i a u ∧
    StripLaw V (L * R^(d-1)) ∧ totalFace d a ι / R^(d-1) = A ∧
    vol (pasteCells u a w V O) = R^d

theorem Layout.area_le {A L : ℝ} (hl : Layout i O a w R A L)
    (hR : 0 < R) (ha : 0 < a) : A ≤ L := by
  obtain ⟨ι,hι,u,V,ho,hf,hu,hs,rfl,_⟩ := hl
  exact (div_le_iff₀ (pow_pos hR _)).mpr (hu.face_le ho hf hs ha)

variable {ι : Type} [Fintype ι] {u : ι → Site d} {q : ι → ℝ}

theorem adjusted_grid (hd : 2 ≤ d) (hv : UnitDomain V) (hc : Convex ℝ V)
    (hρ : 0 < ρ) (hi : Metric.ball 0 ρ ⊆ V) (hp : Patches V i u q)
    (hw : 1 ≤ w) (ha : 10*w < a) (hO : matchesCell O (halfModel i) a w)
    (hB : 0 < B) (hR : B < R) (n : ι → ℕ)
    (hn : ∀ j, 1 ≤ n j ∧ ((n j : ℝ)+2)*a < (R-B)*q j)
    (hA : totalFace d a (GridIndex i n) / R^(d-1) ≤ B / (2*a)) :
    Layout i O a w R (totalFace d a (GridIndex i n) / R^(d-1))
      ((d:ℝ)/ρ * ((R+B)/R)^(d-1)) := by
  let I := GridIndex i n
  have hR0 := hB.trans hR
  have ha0 : 0 < a := by linarith
  let Δ := (Fintype.card I : ℝ) * shiftVolume i O a
  have hΔ : |Δ| ≤ B*R^(d-1) := by
    have hle := (div_le_div_iff₀ (pow_pos hR0 (d-1)) (by positivity : 0 < 2*a)).mp hA
    unfold Δ
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (shift_bound ha0 i O) (Nat.cast_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact hle
  obtain ⟨S,hS,he⟩ := adjust_volume hd hB hR hΔ
  have hS0 := (sub_pos.mpr hR).trans_le hS.1
  have hfit (j) : ((n j : ℝ)+2)*a < S*q j :=
    (hn j).2.trans_le (mul_le_mul_of_nonneg_right hS.1 (hp.pos j).le)
  have hu := hp.grid_sites ha0 hS0 (fun j => (hn j).1) hfit
  obtain ⟨ho,hvol⟩ := dilated_unit hv hS0
  have hf := (hvol.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨I,inferInstance,gridSite u i n a S,dilateSet S V,ho,hf,hu,?_,rfl,?_⟩
  · intro t ht
    apply (strip_dilate hd hv hc hρ hi hS0 t ht).trans
    rw [div_pow,mul_assoc ((d:ℝ)/ρ) _ (R^(d-1)),div_mul_cancel₀ _ (pow_pos hR0 _).ne']
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hS0.le hS.2 _) (by positivity)) ht.le
  rw [hu.volume_pasted hw ha hO ho hf,vol_dilateSet hS0,
    show vol V = 1 by simp [vol,hv.2],mul_one]
  exact he

theorem patch_layouts (hd : 2 ≤ d) (hv : UnitDomain V) (hc : Convex ℝ V)
    (hρ : 0 < ρ) (hi : Metric.ball 0 ρ ⊆ V) (hp : Patches V i u q)
    (hw : 1 ≤ w) (ha : 10*w < a) (hO : matchesCell O (halfModel i) a w) :
    ∃ A L : ℝ → ℝ, Tendsto A atTop (𝓝 (∑ j,faceArea d (q j))) ∧
      Tendsto L atTop (𝓝 ((d:ℝ)/ρ)) ∧
      ∀ᶠ R : ℝ in atTop, Layout i O a w R (A R) (L R) := by
  have ha0 : 0 < a := by linarith
  let T := ∑ j, faceArea d (q j)
  have ht : 0 ≤ T := Finset.sum_nonneg fun j _ => (face_pos d (hp.pos j)).le
  let B := (T+1)*(2*a)
  have hB : 0 < B := by unfold B; positivity
  have hA := grid_area_limit q hp.pos i ha0 B
  have hlim : Tendsto (fun R => ((R+B)/R)^(d-1)) atTop (𝓝 1) :=
    asymptotic_scale _ B (Eventually.of_forall fun R => ⟨by linarith,le_rfl⟩)
  refine ⟨_,_,hA,show Tendsto (fun R => (d:ℝ)/ρ * ((R+B)/R)^(d-1)) atTop
    (𝓝 ((d:ℝ)/ρ)) from by simpa only [mul_one] using hlim.const_mul ((d:ℝ)/ρ),?_⟩
  have htB : T < B/(2*a) := by
    unfold B
    rw [mul_div_cancel_right₀ _ (by positivity : 2*a ≠ 0)]
    exact lt_add_one _
  filter_upwards [hA.eventually (gt_mem_nhds htB),eventually_gt_atTop B,
    eventually_all.mpr fun j => fit_margin ha0 (hp.pos j) B] with R hAR hR hfit
  exact adjusted_grid hd hv hc hρ hi hp hw ha hO hB hR _ hfit hAR.le

end DrumShape
