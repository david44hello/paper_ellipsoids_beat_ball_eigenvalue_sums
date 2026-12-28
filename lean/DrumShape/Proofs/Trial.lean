-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace DrumShape

/-- Axis-direction fraction of kinetic energy for a mode with anisotropy a. -/
def axisFraction (d a : ℝ) := (1 + (d-1)*a) / d

def energyFactor (d a t : ℝ) : ℝ :=
  axisFraction d a * Real.exp (-2*t) + (1 - axisFraction d a) * Real.exp (2*t/(d-1))

theorem factor_upper {d a t : ℝ} (hd : 3 ≤ d) (ht : 0 ≤ t) (hst : t ≤ 1/2)
    (hp : 0 ≤ axisFraction d a) (hp' : axisFraction d a ≤ 1) :
    energyFactor d a t ≤ 1 - 2*t*a + 8*t^2 := by
  have hm : 0 < d-1 := by linarith
  have hd0 : 0 < d := by linarith
  have hb (x : ℝ) (hx : |x| ≤ 2*t) : Real.exp x ≤ 1 + x + 8*t^2 := by
    have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hx.trans (by linarith)))).2
    have hsq : |x|^2 ≤ (2*t)^2 := by gcongr
    rw [sq_abs] at hsq
    nlinarith
  have hneg := hb (-2*t) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hpos := hb (2*t/(d-1)) (by
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*t/(d-1)), div_le_iff₀ hm]
    nlinarith)
  unfold energyFactor
  refine (add_le_add (mul_le_mul_of_nonneg_left hneg hp)
    (mul_le_mul_of_nonneg_left hpos (sub_nonneg.mpr hp'))).trans_eq ?_
  unfold axisFraction
  field_simp
  <;> ring

theorem trial_upper {d t : ℝ} (hd : 3 ≤ d) (ht : 0 ≤ t) (hst : t ≤ 1/2)
    (s : Finset ℕ) (a w lam : ℕ → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ axisFraction d (a i))
    (hp' : ∀ i ∈ s, axisFraction d (a i) ≤ 1)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hl : ∀ i ∈ s, 0 ≤ lam i) :
    ∑ i ∈ s, w i * (lam i * energyFactor d (a i) t) ≤
      (1 + 8*t^2) * (∑ i ∈ s, w i * lam i) -
        2*t * (∑ i ∈ s, w i * lam i * a i) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  calc
    _ ≤ w i * (lam i * (1 - 2*t*a i + 8*t^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (factor_upper hd ht hst (hp i hi) (hp' i hi)) (hl i hi)) (hw i hi)
    _ = _ := by ring
end DrumShape
