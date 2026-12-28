-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.DiskBounds
public import Drum.Defs.Core

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

theorem third_shift {J : ℤ → ℝ} {j : ℝ} (hj : 0 < j) (l : ℤ)
    (h : J l = 0) (hne : J (l+3) ≠ 0)
    (hr : ∀ m : ℤ, J (m+1) = 2*m/j * J m - J (m-1)) :
    slopeQuot J j (l+3) = 2*((l:ℝ)+1)*j^2/(4*(l+1:ℝ)*(l+2:ℝ)-j^2) - l - 3 := by
  have h2 := hr (l+1)
  have h3 := hr (l+2)
  rw [show l+1+1 = l+2 by omega, show l+1-1 = l by omega, h, sub_zero] at h2
  rw [show l+2+1 = l+3 by omega, show l+2-1 = l+1 by omega] at h3
  push_cast at h2 h3
  have hfac : (4*((l : ℝ)+1)*((l : ℝ)+2)-j^2) * J (l+1) =
      j^2 * J (l+3) := by
    rw [h3, h2]
    field_simp [hj.ne']
    ring
  have hd : 4*((l : ℝ)+1)*((l : ℝ)+2)-j^2 ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hfac
    exact (mul_ne_zero (pow_ne_zero 2 hj.ne') hne) hfac.symm
  have hq : j * J (l+2) / J (l+3) =
      2*((l : ℝ)+1)*j^2/(4*((l : ℝ)+1)*((l : ℝ)+2)-j^2) := by
    apply (div_eq_div_iff hne hd).mpr
    rw [h2, ← mul_assoc j, mul_div_cancel₀ _ hj.ne']
    linear_combination (2 * ((l : ℝ)+1)) * hfac
  rw [slopeQuot, show l+3-1 = l+2 by omega, hq]
  push_cast
  ring

end DrumShape
