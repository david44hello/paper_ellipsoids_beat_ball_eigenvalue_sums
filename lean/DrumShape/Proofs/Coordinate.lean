-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.Cut
public import DrumShape.Proofs.Spread

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

def side (z : Euc d) (p : Fin d × Bool) (x : Euc d) :=
  if p.2 then x p.1 - z p.1 else z p.1 - x p.1

theorem side_lip (z : Euc d) (p : Fin d × Bool) :
    LipschitzWith 1 (side z p) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]
  have h : |x p.1 - y p.1| ≤ ‖x - y‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (x - y) p.1
  unfold side
  split_ifs
  · rw [sub_sub_sub_cancel_right]
    exact h
  · rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact h

theorem stacks_cap {U V : Set (Euc d)} (hU : Admissible .stacks U ∨ U = ∅)
    (ho : IsOpen V) (hc : Convex ℝ V) :
    Admissible .stacks (U ∩ V) ∨ U ∩ V = ∅ := by
  rcases hU with ⟨hfin, hbounded, hslices⟩ | rfl
  · by_cases he : U ∩ V = ∅
    · exact Or.inr he
    have hopen := hfin.1.inter ho
    have hsub : U ∩ V ⊆ U := inter_subset_left
    refine Or.inl ⟨⟨hopen, hopen.measure_pos volume (Set.ne_empty_iff_nonempty.mp he),
      (measure_mono hsub).trans_lt hfin.2.2⟩, hbounded.subset hsub, ?_⟩
    filter_upwards [hslices] with h hh
    intro x hx y hy a b ha hb hab
    have hxy := @hh x ⟨hx.1.1, hx.2⟩ y ⟨hy.1.1, hy.2⟩ a b ha hb hab
    exact ⟨⟨hxy.1, hc hx.1.2 hy.1.2 ha hb hab⟩, hxy.2⟩
  · simp

theorem side_convex (z : Euc d) (p : Fin d × Bool) (c w : ℝ) :
    Convex ℝ (lowerCut (side z p) c w) ∧ Convex ℝ (upperCut (side z p) c w) := by
  have hpre (s : Set ℝ) (hs : Convex ℝ s) : Convex ℝ (side z p ⁻¹' s) := by
    intro x hx y hy a b ha hb hab
    change side z p x ∈ s at hx
    change side z p y ∈ s at hy
    change side z p (a • x + b • y) ∈ s
    have he : side z p (a • x + b • y) =
        a • side z p x + b • side z p y := by
      rw [show b = 1 - a by linarith]
      simp only [side, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [he]
    exact hs hx hy ha hb hab
  exact ⟨hpre (Iio (c + 2*w)) (convex_Iio _), hpre (Ioi (c-w)) (convex_Ioi _)⟩

theorem side_le {z x : Euc d} (p : Fin d × Bool) :
    side z p x ≤ dist x z := by
  have h := (side_lip z p).dist_le_mul x z
  have hz : side z p z = 0 := by simp [side]
  rw [hz, Real.dist_eq, sub_zero, NNReal.coe_one, one_mul] at h
  exact (le_abs_self _).trans h

end DrumShape
