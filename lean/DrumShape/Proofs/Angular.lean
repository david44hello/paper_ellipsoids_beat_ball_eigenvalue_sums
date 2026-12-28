-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace DrumShape

/-- In a degree l > 0 separated basis, the coefficient of the
axis stretch at transverse degree j. -/
def angular (d l j : ℝ) : ℝ :=
  (2 * l * (l + d - 2) * (d - 2) - 2 * d * j * (j + d - 3)) /
    ((d - 1) * (2 * l + d - 4) * (2 * l + d))

/-- The sum of the squared raising and lowering coefficients for
multiplication by the first coordinate in a separated spherical basis. -/
def directional (d l j : ℝ) : ℝ :=
  (l-j+1)*(l+j+d-2) / ((2*l+d-2)*(2*l+d)) +
  (l-j)*(l+j+d-3) / ((2*l+d-2)*(2*l+d-4))

theorem angular_eq {d l : ℝ} (hd : 3 ≤ d) (hl : 1 ≤ l) (j : ℝ) :
    angular d l j = (d * directional d l j - 1) / (d-1) := by
  have h1 : 0 < d-1 := by linarith
  have h2 : 0 < 2*l+d-4 := by linarith
  have h3 : 0 < 2*l+d-2 := by linarith
  have h4 : 0 < 2*l+d := by linarith
  unfold angular directional
  field_simp
  ring

theorem angular_top {d l j : ℝ} (hd : 3 ≤ d) (hl : 1 ≤ l)
    (hj : 0 ≤ j) (hjl : j ≤ l) (h : l - j ≤ l / (8*d)) :
    angular d l j ≤ -(1 / (4*d^2)) := by
  have hd0 : 0 < d := by linarith
  have hd1 : 0 < d-1 := by linarith
  have hl0 : 0 < l := by linarith
  have hz : 0 < 2*l+d-4 := by linarith
  have hh : 2*d*(l-j) ≤ l/4 := by
    have := (le_div_iff₀ (by positivity : 0 < 8*d)).mp h
    linarith
  have hc : 2*d*(l-j)*(l+j+d-3) ≤ l*(2*l+d-4) := by
    have h1 := mul_le_mul_of_nonneg_right hh (show 0 ≤ l+j+d-3 by linarith)
    have h2 := mul_le_mul_of_nonneg_left (show l+j+d-3 ≤ 4*(2*l+d-4) by linarith) hl0.le
    linarith
  have hb : (d-1)*(2*l+d) ≤ 4*d^2*l := by
    have h1 : 2*l+d ≤ 4*d*l := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 hd0.le
    nlinarith
  have hnum : 2*l*(l+d-2)*(d-2) - 2*d*j*(j+d-3) ≤ -(l*(2*l+d-4)) := by
    linarith only [hc]
  unfold angular
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hnum (show 0 ≤ 4*d^2 by positivity),
    mul_le_mul_of_nonneg_right hb hz.le]

theorem angular_mass {d l : ℕ} (hd : 3 ≤ d) (hl : 1 ≤ l)
    (m : ℕ → ℕ) (hm : Monotone m) :
    ((∑ j ∈ Finset.range (l+1), (m j : ℝ)) / (16 * (d : ℝ))) *
      (1 / (4 * (d : ℝ)^2))^2 ≤
    ∑ j ∈ Finset.range (l+1), (m j : ℝ) * angular d l j ^ 2 := by
  let k := l / (8*d) + 1
  let b := l+1-k
  have hk : k ≤ l+1 := Nat.succ_le_succ (Nat.div_le_self _ _)
  have hbk : b+k = l+1 := Nat.sub_add_cancel hk
  have hd0 : 0 < d := by omega
  have hnk : (l+1 : ℕ) ≤ 16*d*k := by
    have hlt : l < k * (8*d) := Nat.lt_mul_div_succ l (by positivity : 0 < 8*d) |>.trans_eq
      (Nat.mul_comm _ _)
    nlinarith
  let M := fun i => (m i : ℝ)
  let T := ∑ i ∈ Finset.range k, M (b+i)
  have hlo : ∑ i ∈ Finset.range b, M i ≤ (b:ℝ)*M b := by
    rw [← nsmul_eq_mul, ← Finset.card_range b, ← Finset.sum_const, Finset.card_range]
    exact Finset.sum_le_sum fun i hi => Nat.cast_le.mpr (hm (Finset.mem_range.mp hi).le)
  have hup : (k:ℝ) * M b ≤ T := by
    calc
      _ = ∑ _i ∈ Finset.range k, M b := by simp
      _ ≤ T := Finset.sum_le_sum fun i _ => Nat.cast_le.mpr (hm (Nat.le_add_right b i))
  have ht : 0 ≤ T := by unfold T M; positivity
  have hfrac : (∑ j ∈ Finset.range (l+1), M j) / (16 * (d:ℝ)) ≤ T := by
    rw [← hbk, Finset.sum_range_add, div_le_iff₀ (by positivity : 0 < 16*(d:ℝ))]
    have hk0 : 0 < (k:ℝ) := by unfold k; positivity
    apply le_of_mul_le_mul_left _ hk0
    have hb : (b:ℝ)+k ≤ 16*(d:ℝ)*k := by exact_mod_cast (hbk ▸ hnk : b+k ≤ 16*d*k)
    change (k:ℝ) * ((∑ i ∈ Finset.range b, M i) + T) ≤ _
    linarith only [mul_le_mul_of_nonneg_left hlo hk0.le,
      mul_le_mul_of_nonneg_left hup (Nat.cast_nonneg (α := ℝ) b),
      mul_le_mul_of_nonneg_right hb ht]
  refine le_trans (mul_le_mul_of_nonneg_right hfrac (sq_nonneg _)) ?_
  rw [← hbk, Finset.sum_range_add]
  refine le_add_of_nonneg_of_le (by positivity) ?_
  unfold T
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i < k := Finset.mem_range.mp hi
  have hij : b + i ≤ l := by omega
  have hji : l - (b + i) ≤ l / (8*d) := by unfold k at *; omega
  have hdist : (l:ℝ) - (↑(b+i : ℕ) : ℝ) ≤ l / (8*(d:ℝ)) := by
    rw [← Nat.cast_sub hij, le_div_iff₀ (by positivity : 0 < 8*(d:ℝ))]
    exact_mod_cast (Nat.le_div_iff_mul_le (by positivity : 0 < 8*d)).mp hji
  have hh := angular_top (by exact_mod_cast hd) (by exact_mod_cast hl)
    (Nat.cast_nonneg _) (by exact_mod_cast hij) hdist
  unfold M
  exact mul_le_mul_of_nonneg_left (by
    have hp : 0 ≤ 1 / (4 * (d:ℝ)^2) := by positivity
    nlinarith) (Nat.cast_nonneg _)

end DrumShape
