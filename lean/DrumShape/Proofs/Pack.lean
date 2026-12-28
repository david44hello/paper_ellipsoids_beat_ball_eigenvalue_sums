-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.Height
public import DrumShape.Proofs.Chord
public import DrumShape.Proofs.Spread
public import DrumShape.Proofs.CubeShell
public import DrumShape.Proofs.Far

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

variable {G : Set (Euc d)} {R b : ℝ} {z : Euc d}

theorem cube_eq_box (z : Euc d) {a : ℝ} (ha : 0 < a) :
    cubeAt z a = translateSet (box d a) z := by
  ext x
  simp only [cubeAt,translateSet,box,gauge,mem_ofPred_eq,pi_norm_lt_iff ha,
    Real.norm_eq_abs]
  rfl

theorem cube_volume (z : Euc d) {a : ℝ} (ha : 0 < a) :
    vol (cubeAt z a) = (2*a)^d := by
  rw [cube_eq_box z ha,vol_translateSet,box_volume d ha]

theorem strip_pack (hd : 2 ≤ d) (hg : Admissible .stacks G)
    (q : Euc d) (hq : transverse q) (N : ℕ) :
    vol (⋃ i : Fin N, translateSet (startStrip G q) ((i.val:ℝ) • q)) =
      N * vol (startStrip G q) := by
  let S := fun i : Fin N => translateSet (startStrip G q) ((i.val:ℝ) • q)
  have hs : MeasurableSet (startStrip G q) :=
    hg.1.1.measurableSet.diff (hg.1.1.preimage
      (show Continuous (fun x : Euc d => x-q) by fun_prop)).measurableSet
  have hm (i : Fin N) : MeasurableSet (S i) :=
    hs.preimage (show Measurable (fun x : Euc d => x - (i.val:ℝ) • q) by fun_prop)
  have hv (i : Fin N) : volume (S i) = volume (startStrip G q) := measure_translate _ _
  have hf : volume (startStrip G q) ≠ ⊤ :=
    measure_ne_top_of_subset sdiff_subset hg.1.2.2.ne
  have ha : ∀ᵐ x : Euc d ∂volume, ∀ k : Fin d, k.val = 0 →
      Convex ℝ {y ∈ G | ∀ l : Fin d, l.val = 0 → y l = x k} :=
    ae_all_iff.mpr fun k => (heights_ae k hg.2.2).mono (fun _ h _ => h)
  have hp : Pairwise (Function.onFun (AEDisjoint volume) S) := by
    intro i j hij
    change volume (S i ∩ S j) = 0
    apply measure_mono_null _ (ae_iff.mp ha)
    intro x hx h
    rcases lt_or_gt_of_ne hij with hlt|hlt
    · exact strip_disjoint x q hq h hd hlt hx.1 hx.2
    · exact strip_disjoint x q hq h hd hlt hx.2 hx.1
  change (volume (⋃ i, S i)).toReal = _
  rw [measure_iUnion₀ hp (fun i => (hm i).nullMeasurableSet),tsum_fintype,
    ENNReal.toReal_sum (fun i _ => (hv i).trans_ne hf)]
  simp only [hv,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,vol]

theorem strip_bound (hd : 2 ≤ d) (hg : Admissible .stacks G)
    (hR : 0 < R) (hb : 0 < b) (hbox : G ⊆ cubeAt z (b*R))
    (q : Euc d) (hq : transverse q) :
    vol (startStrip G q) ≤ (2*(b+1))^d * R^d / R * ‖q‖ := by
  by_cases he : q = 0
  · simp [he,startStrip,translateSet,vol]
  have hn := norm_pos_iff.mpr he
  let N := ⌊R/‖q‖⌋₊ + 1
  have hN : R/‖q‖ ≤ N := by
    simpa only [N,Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one (R/‖q‖)).le
  have hi : (⋃ i : Fin N, translateSet (startStrip G q) ((i.val:ℝ) • q)) ⊆
      cubeAt z ((b+1)*R) := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    have ht : (i.val:ℝ) ≤ R/‖q‖ :=
      le_trans (by exact_mod_cast (Nat.le_of_lt_succ i.isLt : i.val ≤ ⌊R/‖q‖⌋₊))
        (Nat.floor_le (by positivity))
    have hu : ‖(i.val:ℝ) • q‖ ≤ R := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
      exact (le_div_iff₀ hn).mp ht
    intro k
    have hh := hbox hi.1 k
    have hk := (PiLp.norm_apply_le ((i.val:ℝ) • q) k).trans hu
    rw [Real.norm_eq_abs] at hk
    change |x k - ((i.val:ℝ) • q) k - z k| < b*R at hh
    apply abs_lt.mpr
    constructor <;> linarith [(abs_lt.mp hh).1,(abs_lt.mp hh).2,
      (abs_le.mp hk).1,(abs_le.mp hk).2]
  have ht : (N:ℝ) * vol (startStrip G q) ≤ (2*(b+1))^d * R^d := by
    rw [← strip_pack hd hg q hq N,← mul_pow,mul_assoc,← cube_volume z (by positivity)]
    exact measureReal_mono hi (cube_finite _ _).2
  have hu := (mul_le_mul_of_nonneg_right hN
    (show 0 ≤ vol (startStrip G q) from ENNReal.toReal_nonneg)).trans ht
  field_simp at hu ⊢
  linarith

theorem stack_shift (hd : 2 ≤ d) (hg : Admissible .stacks G)
    (hR : 0 < R) (hb : 0 < b) (hbox : G ⊆ cubeAt z (b*R))
    (q : Euc d) (hq : transverse q) :
    vol (symmDiff G (translateSet G q)) ≤ 2*(2*(b+1))^d * R^d / R * ‖q‖ := by
  have hm : MeasurableSet (translateSet G q) :=
    (hg.1.1.preimage (show Continuous (fun x : Euc d => x-q) by fun_prop)).measurableSet
  rw [symm_volume hg.1.1.measurableSet hm hg.1.2.2.ne
    ((measure_translate _ _).trans_ne hg.1.2.2.ne),vol_translateSet]
  have he : vol (startStrip G q) + vol (G ∩ translateSet G q) = vol G :=
    measureReal_sdiff_add_inter hm hg.1.2.2.ne
  calc
    _ = 2 * vol (startStrip G q) := by linarith only [he]
    _ ≤ 2 * ((2*(b+1))^d * R^d / R * ‖q‖) :=
      mul_le_mul_of_nonneg_left (strip_bound hd hg hR hb hbox q hq) (by norm_num)
    _ = _ := by ring

end DrumShape
