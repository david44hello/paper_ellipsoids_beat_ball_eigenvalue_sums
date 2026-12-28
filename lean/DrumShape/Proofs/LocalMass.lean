-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Data.EReal.BigOperators
public import DrumShape.Proofs.CellValue
public import DrumShape.Proofs.Escape

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

namespace HeatSum

/-- Local lower estimate in one moving frame, tested against the
averaged ball indicator. The radius is taken large after the sequence
limit. This is deduced from the local measure comparison of Section 10. -/
def LocalMass (J : HeatSum) (d : ℕ) (b : ℝ) : Prop :=
  ∀ (R : ℕ → ℝ) (U : ℕ → Set (Euc d)) (C L : ℝ), Tendsto R atTop atTop →
    (∀ i, IsOpen (U i) ∧ volume (U i) ≤ ENNReal.ofReal (C * R i ^ d)) →
    Tendsto (fun i => R i ^ (1 - (d : ℝ)) * J.value (U i)) atTop (𝓝 L) →
    ∀ (y : ℕ → Euc d) (A : Set (Euc d)), MeasurableSet A → perimeter A ≠ ⊤ →
    localLimit (fun i => translateSet (scaled (R i) (U i)) (-y i)) A →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop, ∀ᶠ i in atTop,
      b * (perimeter A).toReal - ε ≤ J.window (R i) (U i) (y i) r

variable {J : HeatSum} {b : ℝ}

/-- The weak positive lower bound is enough to discard infinite
perimeters in the branch where the costs converge to a finite limit. -/
theorem finite_profile {k : ℕ} (A : Fin k → Set (Euc d)) {c L : ℝ} (hc : 0 < c)
    (h : (c:EReal) * (∑ j, (perimeter (A j) : EReal)) ≤ (L:EReal)) (j : Fin k) :
    perimeter (A j) ≠ ⊤ := by
  intro he
  have ht : (perimeter (A j) : EReal) ≤ (∑ j, (perimeter (A j) : EReal)) :=
    Finset.single_le_sum (f := fun l => (perimeter (A l) : EReal))
      (fun l _ => EReal.coe_ennreal_nonneg (perimeter (A l))) (Finset.mem_univ j)
  rw [he,EReal.coe_ennreal_top,top_le_iff] at ht
  rw [ht,EReal.mul_top_of_pos (EReal.coe_pos.mpr hc)] at h
  exact (EReal.coe_lt_top L).not_ge h

/-- Proposition 11.1 in dimension at least two, given the bridge law and nonnegative
total costs on open sets of finite volume. The local bound and a weak profile bound
have positive coefficients. The density may change sign. -/
theorem separated_lower (hd : 2 ≤ d) (hB : BridgeLaw d)
    (hJ : ∀ U : Set (Euc d), IsOpen U → volume U ≠ ⊤ → 0 ≤ J.value U)
    (hb : 0 < b) (hl : J.LocalMass d b)
    (hweak : ∃ c : ℝ, 0 < c ∧ ProfileLower (d := d) J.value c) :
    ProfileLower (d := d) J.value b := by
  apply profileLower_of_bounded hJ hb
  intro R U C hR hU k hk y A hy hA L hL
  have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨q,hq,hweak⟩ := hweak
  have hlim := hweak R U C hR hU k hk y A hy hA
  rw [(EReal.tendsto_coe.mpr hL).liminf_eq] at hlim
  have hfin := finite_profile A hq hlim
  simp_rw [show ∀ j, (perimeter (A j) : EReal) = ((perimeter (A j)).toReal : EReal)
    from fun j => (EReal.coe_ennreal_toReal (hfin j)).symm]
  rw [← EReal.coe_finsetSum,← EReal.coe_mul,EReal.coe_le_coe_iff]
  apply le_of_forall_pos_le_add
  intro ε hε
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from hk)
  let δ := ε/2/k
  have hdlt : 0 < δ := div_pos (half_pos hε) hk'
  have hlocal : ∀ᶠ r : ℝ in atTop, ∀ j : Fin k, ∀ᶠ i in atTop,
      b * (perimeter (A j)).toReal - δ ≤ J.window (R i) (U i) (y i j) r :=
    eventually_all.mpr fun j => hl R U C L hR hU hL (fun i => y i j) (A j)
      (hA j).1 (hfin j) (hA j).2 δ hdlt
  have herr : Tendsto (fun r : ℝ => J.escapeFactor d * |C| / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨r,hrloc,hr,hsmall⟩ := (hlocal.and ((eventually_gt_atTop 0).and
    (herr.eventually (gt_mem_nhds (half_pos hε))))).exists
  have hdis := eventually_pairwise_disjoint_closedBall hR hy hr
  have hbound : b * (∑ j, (perimeter (A j)).toReal) - (k:ℝ) * δ ≤
      L + J.escapeFactor d * |C| / r := by
    apply ge_of_tendsto (hL.add_const _)
    filter_upwards [hdis, eventually_all.mpr hrloc, hR.eventually (eventually_gt_atTop 0)]
      with i hi hli hRi
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hli j)
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul] at hsum
    exact hsum.trans (J.window_sum hd hB hJ (hU i).1 hRi hr (hU i).2 (y i) hi)
  have heq : (k:ℝ) * δ = ε/2 := mul_div_cancel₀ _ hk'.ne'
  linarith only [hbound,heq,hsmall]

end HeatSum
end DrumShape
