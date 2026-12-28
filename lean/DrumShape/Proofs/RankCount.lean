-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.Blocks

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

namespace BallSpectrum
variable (S : BallSpectrum d)

theorem counts (hd : 3 ≤ d) {K : ℝ} (hK : 0 < K) {N : ℕ}
    (hu : dirichletEig (ball d) (2*N) ≤ K * scale d (2*N))
    (hlarge : 1 ≤ scale d N) (w : ℝ) (hw : 0 ≤ w) :
    countBad N S.depth w ≤
      (4 * (K * (2:ℝ) ^ ((2:ℝ)/d) + 1)) * scale d N * (w+1) := by
  let B := Real.sqrt (K * scale d (2*N))
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hmono := dirichletEig0_mono (d := d) (by omega) (U := ball d)
    Metric.isOpen_ball ⟨0, Metric.mem_ball_self one_pos⟩
  have hB2 : B^2 = K * (2:ℝ) ^ ((2:ℝ)/d) * scale d N := by
    have hp : 0 ≤ scale d (2*N) := by unfold scale; positivity
    rw [show B^2 = K * scale d (2*N) from Real.sq_sqrt (by positivity)]
    unfold scale
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (by positivity), mul_assoc]
  unfold countBad
  refine le_trans (count_near hB hw S.start S.finish ?_) ?_
  · intro n hn
    obtain ⟨hn',hr⟩ := Finset.mem_filter.mp hn
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hn'
    have hb : dirichletEig (ball d) n ≤ K * scale d (2*N) :=
      (hmono (Nat.sub_le_sub_right h2 1)).trans hu
    obtain ⟨hi,hj⟩ := S.indices n h1
    have hleft := S.contains n h1
    exact ⟨S.degree n, S.radial n, Real.le_sqrt_of_sq_le (hi.trans hb),
      Real.le_sqrt_of_sq_le (hj.trans hb), hleft.1.le, hleft.2, hr⟩
  · have he : (B+1)^2 ≤ 2*(K * (2:ℝ)^((2:ℝ)/d) + 1) * scale d N := by
      nlinarith only [sq_nonneg (B-1), hB2, hlarge]
    linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ w+1 by positivity)]

theorem both_bounds (hd : 3 ≤ d) (h : BallWeyl d) :
    ∃ K b : ℝ, 0 < K ∧ 0 < b ∧
    (∀ᶠ N : ℕ in atTop, ∀ w : ℝ, 0 ≤ w → countBad N S.depth w ≤ K * scale d N * (w+1)) ∧
    (∀ᶠ N : ℕ in atTop, ∀ n : ℕ, N ≤ n → b * scale d N ≤ dirichletEig (ball d) n) := by
  obtain ⟨b,K,hb,hK,hW⟩ := h
  refine ⟨4*(K * (2:ℝ)^((2:ℝ)/d) + 1),b,by positivity,hb,?_,?_⟩
  · have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
      tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
    filter_upwards [ht.eventually hW,(scale_large hd).eventually (eventually_ge_atTop 1)]
      with N hN hS
    exact S.counts hd hK hN.2 hS
  · filter_upwards [hW] with N hN n hn
    exact hN.1.trans (dirichletEig0_mono (d := d) (by omega) (U := ball d)
      Metric.isOpen_ball ⟨0, Metric.mem_ball_self one_pos⟩ (Nat.sub_le_sub_right hn 1))

end BallSpectrum
end DrumShape
