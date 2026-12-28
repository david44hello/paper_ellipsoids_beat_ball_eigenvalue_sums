-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.Energy

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

def radiusBin (ρ : ℝ) (n : ℕ) := ρ * (8:ℝ)^n

theorem last_heavy {ρ A P L : ℝ} (hρ : 0 < ρ)
    (f : ℝ → ℝ)
    (h0 : A * ρ * P ≤ f ρ)
    (hhigh : ∀ r, Real.sqrt L ≤ r → f r < A * r * P) :
    ∃ n : ℕ, let r := radiusBin ρ n
      ρ ≤ r ∧ r < Real.sqrt L ∧ A*r*P ≤ f r ∧ f (8*r) ≤ 8*A*P*r := by
  classical
  have hex : ∃ k : ℕ, f (radiusBin ρ k) < A * radiusBin ρ k * P := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (Real.sqrt L / ρ)
      (show (1 : ℝ) < 8 by norm_num)
    refine ⟨k,hhigh _ ?_⟩
    rw [radiusBin,mul_comm]
    exact ((div_lt_iff₀ hρ).mp hk).le
  have hf := Nat.find_spec hex
  have hne : Nat.find hex ≠ 0 := by
    intro he
    rw [he] at hf
    simp only [radiusBin,pow_zero,mul_one] at hf
    exact (not_lt_of_ge h0) hf
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hprev : n < Nat.find hex := by
    rw [hn]
    exact Nat.lt_succ_self n
  have hm : A * radiusBin ρ n * P ≤ f (radiusBin ρ n) :=
    le_of_not_gt (Nat.find_min hex hprev)
  have hs : radiusBin ρ n < Real.sqrt L :=
    lt_of_not_ge fun h => (not_lt_of_ge hm) (hhigh _ h)
  refine ⟨n,?_,hs,hm,?_⟩
  · change ρ ≤ ρ * (8 : ℝ)^n
    exact le_mul_of_one_le_right hρ.le (one_le_pow₀ (by norm_num))
  · have he : radiusBin ρ n.succ = 8 * radiusBin ρ n := by
      unfold radiusBin
      rw [pow_succ]
      ring
    rw [hn,he] at hf
    exact hf.le.trans_eq (by ring)

theorem radius_bins {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∃ bins : Finset ℕ,
      bins.Nonempty ∧ (bins.card:ℝ) ≤ C * Real.log L ∧
      ∀ n : ℕ, radiusBin ρ n < Real.sqrt L → n ∈ bins := by
  have h8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  refine ⟨2 / Real.log 8 + 1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_gt_atTop 1,
    Real.tendsto_log_atTop.eventually_gt_atTop |Real.log ρ|] with L hL h1 hlog
  have hp : 0 < Real.log L := zero_lt_one.trans h1
  let B := (2 / Real.log 8) * Real.log L
  have hB : 0 ≤ B := by
    unfold B
    positivity
  refine ⟨Finset.range (⌊B⌋₊ + 1),⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩,?_,?_⟩
  · rw [Finset.card_range,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add (Nat.floor_le hB) h1.le
  · intro n hn
    have hs : Real.sqrt L ≤ L := by
      refine Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hL,?_⟩
      rw [sq]
      exact le_mul_of_one_le_right (zero_le_one.trans hL) hL
    have hr : 0 < radiusBin ρ n := by
      unfold radiusBin
      positivity
    have h := Real.log_lt_log hr (hn.trans_le hs)
    rw [radiusBin,Real.log_mul hρ.ne' (show (8 : ℝ)^n ≠ 0 by positivity),
      Real.log_pow] at h
    refine Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_))
    unfold B
    rw [div_mul_eq_mul_div,le_div_iff₀ h8]
    linarith only [h,hlog,neg_le_abs (Real.log ρ)]

end DrumShape
