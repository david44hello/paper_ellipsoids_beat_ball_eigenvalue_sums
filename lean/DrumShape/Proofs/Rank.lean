-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.RankCount

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

namespace BallSpectrum
variable (S : BallSpectrum d)

/-- For `0 < t ≤ 1/2`, the ellipsoid eigenvalues are nondecreasing in the index and an
`ExpansionMatrix` realizes the scaled energies below. In the separated construction with
`d ≥ 3` and `Rellich`, `axisFraction d (S.slope i)` is the first-direction kinetic energy fraction. -/
def TransportLaw : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1/2 → Monotone (dirichletEig0 (ellipsoid d t)) ∧
    Nonempty (ExpansionMatrix (dirichletEig0 (ellipsoid d t))
      (fun i => dirichletEig0 (ball d) i * energyFactor d (S.slope i) t))

theorem all_blocks (hd : 3 ≤ d) (n : ℕ) (hn : 1 ≤ n) :
    ∃ κ : ℝ, κ * (S.block n).card ≤ ∑ i ∈ S.block n, (S.slope i)^2 ∧
      κ * S.depth n = variance d * S.depth n := by
  by_cases h : 1 ≤ S.degree n
  · exact ⟨variance d, S.square_mass hd n hn h, rfl⟩
  have hs : S.right n = S.left n + 1 := S.simple_radial n hn (by omega)
  have hl : S.left n < n := (S.contains n hn).1
  have hh : n ≤ S.right n := (S.contains n hn).2
  have he : S.depth n = 0 := by
    unfold depth margin
    rw [show S.right n = n by omega, sub_self, min_eq_right (by
      exact sub_nonneg.mpr (Nat.cast_le.mpr hl.le))]
  exact ⟨0, by rw [zero_mul]; positivity, by rw [he,mul_zero,mul_zero]⟩

theorem trial_gain (hd : 3 ≤ d) (hT : S.TransportLaw) (n : ℕ) (hn : 1 ≤ n)
    (t : ℝ) (ht : 0 < t) (hst : t ≤ 1/2) :
    2*t*variance d*S.depth n*dirichletEig (ball d) n -
      8*t^2*n*dirichletEig (ball d) n ≤ gain d n t := by
  let e := dirichletEig0 (ball d)
  let L := dirichletEig (ball d) n
  let w := takeWeight S.slope (S.left n) (S.right n) n
  have hl : S.left n < n := (S.contains n hn).1
  have hu : n ≤ S.right n := (S.contains n hn).2
  have hw : ∀ i, w i ∈ Icc (0:ℝ) 1 := takeWeight_range hl hu (S.abs_slope hd)
  have he : ∀ i, 0 ≤ e i := dirichletEig0_nonneg _
  have hL : 0 ≤ L := he (n-1)
  obtain ⟨κ,hsq,hκ⟩ := S.all_blocks hd n hn
  obtain ⟨hw1,hw2,hw3⟩ := takeWeight_sums (e := e) (a := S.slope)
    hl hu hL (S.eigen n hn) (S.isotropy n hn) (S.full_trace_zero n hn) hsq
  obtain ⟨hm,⟨M⟩⟩ := hT t ht hst
  have hupp := (transport_trace M hm (Finset.range (S.right n)) w (fun i _ => hw i) n hw1).trans
    (trial_upper (d := (d:ℝ)) (by exact_mod_cast hd) ht.le hst _ S.slope w e
      (fun i _ => (S.fraction i).1) (fun i _ => (S.fraction i).2)
      (fun i _ => (hw i).1) (fun i _ => he i))
  change (∑ i ∈ Finset.range (S.right n), w i * e i) = sumEig (ball d) n at hw2
  change κ * S.depth n * L ≤ ∑ i ∈ Finset.range (S.right n), w i * e i * S.slope i at hw3
  rw [hκ] at hw3
  rw [hw2] at hupp
  have hmono := dirichletEig0_mono (d := d) (by omega) (U := ball d)
    Metric.isOpen_ball ⟨0, Metric.mem_ball_self one_pos⟩
  have hsum : sumEig (ball d) n ≤ n * L := by
    unfold sumEig
    calc
      _ ≤ ∑ _i ∈ Finset.range n, L := Finset.sum_le_sum fun i hi =>
        hmono (show i ≤ n-1 by have := Finset.mem_range.mp hi; omega)
      _ = _ := by simp
  change sumEig (ellipsoid d t) n ≤ _ at hupp
  change 2*t*variance d*S.depth n*L - 8*t^2*n*L ≤ sumEig (ball d) n - sumEig (ellipsoid d t) n
  linarith only [hupp, mul_le_mul_of_nonneg_left hw3 (show 0 ≤ 2*t by positivity),
    mul_le_mul_of_nonneg_left hsum (sq_nonneg t)]

/-- Theorem 1.1 for d ≥ 3 under the separated-spectrum, transport and
leading Weyl inputs stated above. -/
theorem theorem_1_1 (hd : 3 ≤ d) (hT : S.TransportLaw) (hW : BallWeyl d) :
    RankConclusion d := by
  obtain ⟨K,b,hK,hb,hc,hl⟩ := S.both_bounds hd hW
  exact rank_from_margins hd S.depth hK (variance_pos hd) hb (S.trial_gain hd hT) hc hl

end BallSpectrum
end DrumShape
