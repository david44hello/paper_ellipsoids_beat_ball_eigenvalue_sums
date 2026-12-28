-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.Blocks

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

namespace BallSpectrum
variable (S : BallSpectrum d)
def goodModes (lo hi : ℕ) := (Finset.Ico lo hi).filter (fun i => variance d/4 ≤ S.slope i)
def ends (N : ℕ) := (Finset.range N).filter (fun i => S.right (i+1) = i+1)
theorem good_mass (hd : 3 ≤ d) {lo hi : ℕ} (hle : lo ≤ hi)
    (hblock : ∀ n, lo < n → n ≤ hi → lo ≤ S.left n)
    (hh : hi = 0 ∨ S.right hi = hi) :
    variance d * ((hi:ℝ) - lo) / 2 ≤ 2 * (S.goodModes lo hi).card +
      variance d * (S.ends hi).card := by
  have hv := variance_pos hd
  let w (i : ℕ) := if variance d / 4 ≤ S.slope i then (2 : ℝ) else 0
  have hw (i : ℕ) : 0 ≤ w i := by
    unfold w
    split <;> norm_num
  have hpoint (i : ℕ) : (S.slope i)^2 + S.slope i ≤ w i + variance d / 2 := by
    obtain ⟨hl, hu⟩ := abs_le.mp (S.abs_slope hd i)
    rw [sq]
    rcases le_total (S.slope i) 0 with h | h
    · linarith only [mul_le_mul_of_nonpos_right hl h, hw i, hv]
    have hs := mul_le_mul_of_nonneg_right hu h
    unfold w
    split
    · linarith only [hs, hu, hv]
    · rename_i hbad
      linarith only [hs, lt_of_not_ge hbad]
  have hcount (a b : ℕ) (hab : a ≤ b) :
      2 * ((S.goodModes a b).card : ℝ) =
        (∑ i ∈ Finset.range b, w i) - ∑ i ∈ Finset.range a, w i := by
    rw [sum_split hab w, add_sub_cancel_left]
    calc
      _ = ∑ _i ∈ S.goodModes a b, (2 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = _ := by simp only [goodModes, Finset.sum_filter, w]
  induction hi using Nat.strong_induction_on with
  | ind hi ih =>
    by_cases heq : lo = hi
    · rw [heq, sub_self, mul_zero, zero_div]
      positivity
    have hlt : lo < hi := lt_of_le_of_ne hle heq
    have hn : 1 ≤ hi := by omega
    have hr : S.right hi = hi := hh.resolve_left (by omega)
    let k := S.left hi
    have hk : k < hi := (S.contains hi hn).1
    have hl : lo ≤ k := hblock hi hlt le_rfl
    have hprev : k = 0 ∨ S.right k = k := by
      by_cases hz : k = 0
      · exact Or.inl hz
      exact Or.inr (S.previous hi hn k rfl (Nat.one_le_iff_ne_zero.mpr hz))
    have ihk := ih k hk hl (fun n hln hnk => hblock n hln (hnk.trans hk.le)) hprev
    have hends : (S.ends k).card + 1 ≤ (S.ends hi).card := by
      apply Nat.succ_le_of_lt
      refine Finset.card_lt_card ⟨fun i hi' => ?_, fun hsub => ?_⟩
      · simp only [ends, Finset.mem_filter, Finset.mem_range] at hi' ⊢
        exact ⟨hi'.1.trans hk, hi'.2⟩
      · have hm : hi - 1 ∈ S.ends hi := by
          simp only [ends, Finset.mem_filter, Finset.mem_range, Nat.sub_add_cancel hn]
          exact ⟨by omega, hr⟩
        have hm' := hsub hm
        simp only [ends, Finset.mem_filter, Finset.mem_range] at hm'
        omega
    have he : ((S.ends k).card : ℝ) + 1 ≤ (S.ends hi).card := by
      exact_mod_cast hends
    have hstep : variance d * ((hi : ℝ) - k) / 2 ≤
        (∑ i ∈ Finset.Ico k hi, w i) + variance d := by
      by_cases hz : S.degree hi = 0
      · have hs : hi = k + 1 := hr.symm.trans (S.simple_radial hi hn hz)
        have hs' : (hi : ℝ) = k + 1 := by exact_mod_cast hs
        have hnonneg : 0 ≤ ∑ i ∈ Finset.Ico k hi, w i :=
          Finset.sum_nonneg fun i _ => hw i
        rw [hs']
        linarith only [hnonneg, hv]
      · have hm := S.square_mass hd hi hn (Nat.one_le_iff_ne_zero.mpr hz)
        have hzero : ∑ i ∈ S.block hi, S.slope i = 0 := S.isotropy hi hn
        have hu : (∑ i ∈ S.block hi, ((S.slope i)^2 + S.slope i)) ≤
            ∑ i ∈ S.block hi, (w i + variance d / 2) :=
          Finset.sum_le_sum fun i _ => hpoint i
        rw [Finset.sum_add_distrib, hzero, add_zero, Finset.sum_add_distrib,
          Finset.sum_const, nsmul_eq_mul] at hu
        have ht := hm.trans hu
        have hb : S.block hi = Finset.Ico k hi := by rw [block, hr]
        rw [hb, Nat.card_Ico, Nat.cast_sub hk.le] at ht
        linarith only [ht, hv]
    rw [hcount lo k hl] at ihk
    rw [hcount lo hi hle, sum_split hk.le w]
    linarith only [ihk, hstep, mul_le_mul_of_nonneg_left he hv.le]
end BallSpectrum

end DrumShape
