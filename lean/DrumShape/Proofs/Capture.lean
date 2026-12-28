-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Data.EReal.BigOperators
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.Far

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

/-- The profile extraction used in the proof of Lemma 5.1 of Shapes.
This formulation asks only for a finite collection at each tolerance.
The hypothesis is a uniform bound on the order-one cost. -/
def ProfileExtraction (d : ℕ) : Prop :=
  ∀ (E : ℕ → ℝ) (U : ℕ → Set (Euc d)), Tendsto E atTop atTop →
    (∀ i, 0 < E i) → (∀ i, UnitDomain (U i)) →
    (∃ M : ℝ, ∀ i, energyCost (excess 1) (E i) (U i) ≤ M) →
    ∀ η : ℝ, 0 < η → ∃ (n : ℕ → ℕ), StrictMono n ∧
    ∃ (k : ℕ), 1 ≤ k ∧ ∃ (y : ℕ → Fin k → Euc d) (A : Fin k → Set (Euc d)),
      (∀ j l, j ≠ l → Tendsto (fun i => dist (y i j) (y i l)) atTop atTop) ∧
      (∀ j, MeasurableSet (A j) ∧ volume (A j) ≤ 1 ∧ perimeter (A j) ≠ ⊤ ∧
        localLimit (fun i => translateSet (U (n i)) (-y i j)) (A j)) ∧
      1 - η ≤ ∑ j, vol (A j)

theorem one_control (h : MeansUpperOne d) :
    ∃ K : ℝ, 0 < K ∧ ∀ V : Set (Euc d), IsFiniteVolOpen V → excess 1 V ≤ K * loss V 1 := by
  have hw := weylConst_pos zero_le_one d
  refine ⟨weylConst 1 d * (1+6*timeScale d 1 1),by unfold timeScale; positivity,?_⟩
  intro V hv
  have heq : excess 1 V = weylConst 1 d * freq V 1 1 := by
    simp only [excess,freq,one_pow,Real.one_rpow,mul_one]
    field_simp
  rw [heq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h V hv) hw.le

theorem bounded_for_extraction (hm : MeansUpperOne d) {Y : Set (Euc d) → ℝ}
    {c M : ℝ} (hc : 0 < c)
    (hY : ∀ V : Set (Euc d), IsOpen V → volume V ≠ ⊤ → c * loss V 1 ≤ Y V)
    (E : ℕ → ℝ) (U : ℕ → Set (Euc d)) (he : ∀ i, 0 < E i)
    (hu : ∀ i, UnitDomain (U i)) (hb : ∀ i, energyCost Y (E i) (U i) ≤ M) :
    ∃ K : ℝ, ∀ i, energyCost (excess 1) (E i) (U i) ≤ K := by
  obtain ⟨K,hK,h⟩ := one_control hm
  refine ⟨K*M/c,?_⟩
  intro i
  have hr := Real.sqrt_pos.mpr (he i)
  obtain ⟨ho,hv⟩ := dilated_unit (hu i) hr
  have hv' := hv.trans_lt ENNReal.ofReal_lt_top
  have hV := h _ ⟨ho, hv.symm ▸ ENNReal.ofReal_pos.mpr (pow_pos hr d), hv'⟩
  have hp := Real.rpow_nonneg hr.le (1-(d:ℝ))
  rw [le_div_iff₀ hc]
  unfold energyCost at *
  linarith only [mul_le_mul_of_nonneg_left hV (mul_nonneg hc.le hp),
    mul_le_mul_of_nonneg_left (hY _ ho hv'.ne) (mul_nonneg hK.le hp),
    mul_le_mul_of_nonneg_left (hb i) hK.le]

theorem profile_lower_unit {Y : Set (Euc d) → ℝ} {b M : ℝ}
    (h : ProfileLower Y b) (E : ℕ → ℝ) (U : ℕ → Set (Euc d))
    (ht : Tendsto E atTop atTop) (he : ∀ i, 0 < E i) (hu : ∀ i, UnitDomain (U i))
    (hb : ∀ i, energyCost Y (E i) (U i) ≤ M) {k : ℕ} (hk : 1 ≤ k)
    (y : ℕ → Fin k → Euc d) (A : Fin k → Set (Euc d))
    (hy : ∀ j l, j ≠ l → Tendsto (fun i => dist (y i j) (y i l)) atTop atTop)
    (hA : ∀ j, MeasurableSet (A j) ∧ volume (A j) ≤ 1 ∧ perimeter (A j) ≠ ⊤ ∧
      localLimit (fun i => translateSet (U i) (-y i j)) (A j)) :
    b * (∑ j, (perimeter (A j)).toReal) ≤ M := by
  let R := fun i => Real.sqrt (E i)
  let V := fun i => dilateSet (R i) (U i)
  have hr (i) : 0 < R i := Real.sqrt_pos.mpr (he i)
  have hR : Tendsto R atTop atTop := Real.tendsto_sqrt_atTop.comp ht
  have hV (i) : IsOpen (V i) ∧ volume (V i) ≤ ENNReal.ofReal (1*R i ^ d) := by
    rw [one_mul]
    exact ⟨(dilated_unit (hu i) (hr i)).1,(dilated_unit (hu i) (hr i)).2.le⟩
  have hscale (i) : scaled (R i) (V i) = U i := by
    unfold scaled V
    rw [dilate_twice,inv_mul_cancel₀ (hr i).ne']
    ext x
    simp [dilateSet]
  have hlim := h R V 1 hR hV k hk y A hy (fun j => ⟨(hA j).1,by
    simp_rw [hscale]
    exact (hA j).2.2.2⟩)
  apply EReal.coe_le_coe_iff.mp
  rw [EReal.coe_mul,EReal.coe_finsetSum]
  simp_rw [show ∀ j, ((perimeter (A j)).toReal : EReal) = (perimeter (A j) : EReal) from
    fun j => EReal.coe_ennreal_toReal (hA j).2.2.1]
  refine hlim.trans (liminf_le_of_frequently_le ?_)
  exact (Eventually.of_forall fun i => EReal.coe_le_coe_iff.mpr (hb i)).frequently

theorem captured_bound (hd : 2 ≤ d) (hm : MeansUpperOne d) (hex : ProfileExtraction d)
    {C : ℝ} (hC : 0 < C) (hi : QuantitativeIso d C)
    {Y : Set (Euc d) → ℝ} {b c M δ : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hY : ∀ V : Set (Euc d), IsOpen V → volume V ≠ ⊤ → c*loss V 1 ≤ Y V)
    (h : ProfileLower Y b) (hδ : δ ∈ Icc (0:ℝ) 2)
    (E : ℕ → ℝ) (U : ℕ → Set (Euc d)) (ht : Tendsto E atTop atTop)
    (he : ∀ i, 0 < E i) (hu : ∀ i, UnitDomain (U i)) (hfar : ∀ i, Far δ (U i))
    (hM : ∀ i, energyCost Y (E i) (U i) ≤ M) :
    b * ballArea d * (1+isoGain d C*δ^2) ≤ M := by
  let T := b * ballArea d * (1+isoGain d C*δ^2)
  have hp : 0 ≤ ballArea d := ENNReal.toReal_nonneg
  have hg := isoGain_pos hd hC
  have hn : 0 ≤ T := by unfold T; positivity
  have hs : ∀ η : ℝ, 0 < η → T*(1-η) ≤ M := by
    intro η hη
    obtain ⟨n,hns,k,hk,y,A,hy,ha,hmass⟩ :=
      hex E U ht he hu (bounded_for_extraction hm hc hY E U he hu hM) η hη
    have hl := profile_lower_unit h (E ∘ n) (U ∘ n) (ht.comp hns.tendsto_atTop)
      (fun i => he _) (fun i => hu _) (fun i => hM _) hk y A hy ha
    apply le_trans (mul_le_mul_of_nonneg_left hmass hn)
    refine le_trans ?_ hl
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    let F := fun i => translateSet (U (n i)) (-y i j)
    have hF (i) : UnitDomain (F i) := by
      exact ⟨(hu _).1.preimage (show Continuous (fun x : Euc d => x - (-y i j)) by fun_prop),
        (measure_translate _ _).trans (hu _).2⟩
    have hf (i) : Far δ (F i) := (hfar _).translate _
    have hab := inherited_gap (by omega) (ha j).1 (ha j).2.1 hF hf (ha j).2.2.2
    have hpp := profile_perimeter hd hC hi hδ (ha j).1 (ha j).2.1 (ha j).2.2.1 hab
    unfold T
    linarith only [mul_le_mul_of_nonneg_left hpp hb.le]
  have hl : Tendsto (fun η : ℝ => T*(1-η)) (𝓝[>] 0) (𝓝 T) := by
    simpa using (show ContinuousWithinAt (fun η : ℝ => T*(1-η)) (Ioi 0) 0 by fun_prop).tendsto
  exact le_of_tendsto hl (Filter.mem_of_superset self_mem_nhdsWithin hs)

end DrumShape
