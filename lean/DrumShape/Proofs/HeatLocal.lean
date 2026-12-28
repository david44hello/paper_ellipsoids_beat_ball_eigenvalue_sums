-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.SignedHeat

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

namespace HeatSum

variable (J : HeatSum)

def maxTime : ℝ := 1 + ∑ a ∈ J.indices, (a+1)

def decay : ℝ := 1 / (32 * J.maxTime)

def prefactor (d : ℕ) := 1 + ∑ a ∈ J.indices, |J.coeff a| * peakCost d (a+1)

def tail (d : ℕ) (r : ℝ) := J.prefactor d * Real.exp (-J.decay * r^2)

theorem maxTime_pos : 0 < J.maxTime :=
  add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ ha => (J.time_pos ha).le)

theorem decay_pos : 0 < J.decay := one_div_pos.mpr (mul_pos (by norm_num) J.maxTime_pos)

theorem prefactor_pos (d : ℕ) : 0 < J.prefactor d := by
  refine add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ ha => ?_)
  exact mul_nonneg (abs_nonneg _) (peakCost_pos _ (J.time_pos ha)).le

theorem tail_pos (d : ℕ) (r : ℝ) : 0 < J.tail d r := mul_pos (J.prefactor_pos d) (Real.exp_pos _)

theorem exp_le {a : ℝ} (ha : a ∈ J.indices) (r : ℝ) :
    Real.exp (-(r^2)/(32*(a+1))) ≤ Real.exp (-J.decay*r^2) := by
  have ht : a+1 ≤ J.maxTime := (Finset.single_le_sum (f := fun s : ℝ => s+1)
    (fun _ hs => (J.time_pos hs).le) ha).trans (le_add_of_nonneg_left zero_le_one)
  rw [Real.exp_le_exp,neg_mul,neg_div,neg_le_neg_iff,decay,one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (sq_nonneg _)
    (mul_pos (by norm_num) (J.time_pos ha)) (mul_le_mul_of_nonneg_left ht (by norm_num))

theorem sum_error (d : ℕ) (r : ℝ) {f : ℝ → ℝ}
    (h : ∀ a ∈ J.indices, f a ≤ |J.coeff a| * (peakCost d (a+1) * Real.exp (-(r^2)/(32*(a+1))))) :
    ∑ a ∈ J.indices, f a ≤ J.tail d r := by
  unfold tail prefactor
  rw [add_mul,Finset.sum_mul]
  apply le_add_of_nonneg_of_le (by positivity)
  refine Finset.sum_le_sum fun a ha => (h a ha).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (J.exp_le ha r)
    (mul_nonneg (abs_nonneg _) (peakCost_pos _ (J.time_pos ha)).le)

variable {U V : Set (Euc d)} {x : Euc d} {r : ℝ}

theorem ell_local_mono (hd : 1 ≤ d) (hb : BridgeLaw d) (hu : IsOpen U)
    (hv : IsOpen V) (hr : 0 < r) (hx : x ∈ U) (hsub : U ∩ Metric.ball x r ⊆ V) :
    J.ell V x ≤ J.ell U x + J.tail d r := by
  rw [add_comm,← sub_le_iff_le_add]
  unfold ell j absolute
  rw [← Finset.sum_sub_distrib]
  refine J.sum_error _ _ fun a ha => ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (single_locality hd hb hu hv
    (J.time_pos ha) hr hx hsub) (abs_nonneg _)

theorem abs_j_local (hd : 1 ≤ d) (hb : BridgeLaw d) (hu : IsOpen U)
    (hv : IsOpen V) (hr : 0 < r) (h : ∀ y ∈ Metric.ball x r, y ∈ U ↔ y ∈ V) :
    |J.j V x - J.j U x| ≤ J.tail d r := by
  by_cases hx : x ∈ U
  · have hxV := (h x (Metric.mem_ball_self hr)).mp hx
    unfold j
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine J.sum_error _ _ fun a ha => ?_
    have ht : 0 < a+1 := J.time_pos ha
    rw [← mul_sub,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [abs_le,neg_le_sub_iff_le_add,← sub_le_iff_le_add']
    exact ⟨single_locality hd hb hv hu ht hr hxV (fun y hy => (h y hy.2).mpr hy.1),
      single_locality hd hb hu hv ht hr hx (fun y hy => (h y hy.2).mp hy.1)⟩
  have hn : x ∉ V := fun hvx => hx ((h x (Metric.mem_ball_self hr)).mpr hvx)
  rw [J.j_off hx,J.j_off hn,sub_zero,abs_zero]
  exact (J.tail_pos _ _).le

theorem ell_interior (hd : 1 ≤ d) (hu : IsOpen U)
    (hr : 0 < r) (h : Metric.ball x r ⊆ U) :
    J.ell U x ≤ J.tail d r := by
  refine J.sum_error _ _ fun a ha => ?_
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hp := J.time_pos ha
  apply le_trans _ (ball_density_bound hd hp hr x)
  have hx := Metric.mem_ball_self (x := x) hr
  rw [density,density,indicator_of_mem (h hx),indicator_of_mem hx]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (HeatDomain.kernel_mono hu h _ x x)
    (by positivity)) _

/-- Lemma 8.2. In positive dimension and given the diagonal bridge law, agreement of
two open sets on a ball of positive radius gives the same tail bound on both density
differences at its center. -/
theorem lemma_8_2 (hd : 1 ≤ d) (hb : BridgeLaw d) (hu : IsOpen U)
    (hv : IsOpen V) (hr : 0 < r) (h : ∀ y ∈ Metric.ball x r, y ∈ U ↔ y ∈ V) :
    |J.j V x - J.j U x| ≤ J.tail d r ∧ |J.ell V x - J.ell U x| ≤ J.tail d r := by
  refine ⟨J.abs_j_local hd hb hu hv hr h,?_⟩
  have hh := J.absolute.abs_j_local hd hb hu hv hr h
  simpa only [ell,tail,prefactor,decay,maxTime,absolute,abs_abs] using hh

end HeatSum
end DrumShape
