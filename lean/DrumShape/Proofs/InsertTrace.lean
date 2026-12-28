-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.BandCover
public import DrumShape.Proofs.HotEnergy

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Real BallSpectrum

theorem first_trace {U : Set (Euc d)} (hd : 1 ≤ d) (hu : IsFiniteVolOpen U) (E : ℝ) :
    riesz U 1 E = ∑ i ∈ Finset.range (dirichletCount U E), (E-dirichletEig0 U i) := by
  rw [riesz_finite hd hu one_pos]
  refine Finset.sum_congr rfl fun i hi => ?_
  have he : dirichletEig0 U i ≤ E := (le_dirichletCount_iff_eig_le hd hu
    (Nat.succ_pos i)).mp (Finset.mem_range.mp hi)
  rw [rpow_one,max_eq_left (sub_nonneg.mpr he)]

namespace BallSpectrum
variable (S : BallSpectrum d) {L E t b C A r ρ K : ℝ}

def trialMode (i : ℕ) (t : ℝ) := dirichletEig0 (ball d) i * energyFactor d (S.slope i) t

theorem trial_mode_le (hd : 3 ≤ d) (ht : 0 < t) (ht' : t ≤ 1/2) (i : ℕ) :
    S.trialMode i t ≤ dirichletEig0 (ball d) i * (1 - 2*t*S.slope i + 8*t^2) :=
  mul_le_mul_of_nonneg_left (factor_upper (by exact_mod_cast hd) ht.le ht'
    (S.fraction i).1 (S.fraction i).2) (dirichletEig0_nonneg _ _)

theorem base_trace (hd : 3 ≤ d) (hL : 0 < L) (hE : E ≤ 2*L)
    (h : WindowBounds d b C L) (ht : 0 < t) (ht' : t ≤ 1/2) :
    riesz (ball d) 1 E - 16*C*t^2*L^2*bandUnit d L ≤
      ∑ i ∈ Finset.range (ballCount d E), (E - S.trialMode i t) := by
  let N := ballCount d E
  let x := dirichletEig0 (ball d)
  have hd' : 1 ≤ d := by omega
  have hcard : (N:ℝ) ≤ C*L*bandUnit d L :=
    (Nat.cast_le.mpr (count_mono hd' (unitBall_example d) hE)).trans h.cap
  have hs : (∑ i ∈ Finset.range N, x i) ≤ C*L*bandUnit d L*(2*L) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range N, 2*L := Finset.sum_le_sum fun i hi =>
        ((ball_index hd _ i).mp (Finset.mem_range.mp hi)).trans hE
      _ ≤ _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
                  exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have he : (∑ i ∈ Finset.range N, x i * S.slope i) = 0 := S.zero_at_count hd E
  have hb : (∑ i ∈ Finset.range N, S.trialMode i t) ≤
      (∑ i ∈ Finset.range N, x i) - 2*t*(∑ i ∈ Finset.range N, x i * S.slope i) +
        8*t^2*(∑ i ∈ Finset.range N, x i) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (S.trial_mode_le hd ht ht' i).trans_eq (by unfold x; ring)
  rw [he] at hb
  rw [first_trace (U := ball d) hd' (unitBall_example d),Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  change (∑ _i ∈ Finset.range N, E) - (∑ i ∈ Finset.range N, x i) - _ ≤ _
  linarith only [hb,mul_le_mul_of_nonneg_left hs (sq_nonneg t)]

theorem inserted_mode (hd : 3 ≤ d) (hL : 0 < L) (ht : 0 < t) (ht' : t ≤ 1/2)
    (hk : 12 ≤ K * variance d) (he : t*L = K*r) (hr : 0 < r)
    (hs : 16*t ≤ variance d/4) {i : ℕ} (hi : chosen S L i)
    (hE : dirichletEig0 (ball d) i - E ≤ 3*r) :
    r ≤ E - S.trialMode i t := by
  let x := dirichletEig0 (ball d) i
  have hl : L ≤ x := le_trans (show L ≤ centerLo L by unfold centerLo; linarith) hi.1.1
  have hq : 0 < x := hL.trans_le hl
  have hv := variance_pos hd
  have h1 : 12*r ≤ t*x*variance d := by
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl ht.le) hv.le
    rw [he] at h2
    linarith only [h2,mul_le_mul_of_nonneg_right hk hr.le]
  have h2 := mul_le_mul_of_nonneg_left hi.2 (mul_pos ht hq).le
  have h3 := mul_le_mul_of_nonneg_left hs (mul_pos ht hq).le
  have h4 := S.trial_mode_le hd ht ht' i
  unfold x at h1 h2 h3
  linarith only [hE,h1,h2,h3,h4,hr]

variable [NeZero d]

theorem insert_trace (hd : 3 ≤ d) (hT : S.TransportLaw)
    (hL : 0 < L) (hE : E ≤ 2*L) (h : WindowBounds d b C L)
    (ht : 0 < t) (ht' : t ≤ 1/2) (hk : 12 ≤ K * variance d)
    (he : t*L = K*r) (hr : 0 < r) (hs : 16*t ≤ variance d/4)
    (s : Selected S L A ρ) {i : ℕ} (hri : r = radiusBin ρ (s.tag i))
    (hin : E ∈ s.span i) (hoff : Regular (ball d) E) :
    r * (nearby s.J (dirichletEig0 (ball d)) i r).card - 16*C*K^2*r^2*bandUnit d L ≤
      riesz (ellipsoid d t) 1 E - riesz (ball d) 1 E := by
  let J := nearby s.J (dirichletEig0 (ball d)) i r
  let x := dirichletEig0 (ball d)
  let N := ballCount d E
  have hspan : x i - 2*r ≤ E ∧ E ≤ x i-r := by rw [hri]; exact hin
  have hm (j) (hj : j ∈ J) : j ∈ s.J ∧ |x j - x i| ≤ r := Finset.mem_filter.mp hj
  have hdj : Disjoint (Finset.range N) J := by
    refine Finset.disjoint_left.mpr fun j hj hj' => ?_
    have hle : x j ≤ E := (ball_index hd E j).mp (Finset.mem_range.mp hj)
    exact hoff j (le_antisymm hle (by linarith [(abs_le.mp (hm j hj').2).1]))
  have hw : r * (J.card:ℝ) ≤ ∑ j ∈ J, (E-S.trialMode j t) := by
    rw [mul_comm,← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun j hj => S.inserted_mode hd hL ht ht' hk he hr hs
      (s.mode j (hm j hj).1) (by change x j - E ≤ _; linarith [(abs_le.mp (hm j hj).2).2])
  obtain ⟨_,⟨M⟩⟩ := hT t ht ht'
  have hu : (∑ j ∈ Finset.range N ∪ J, (E-S.trialMode j t)) ≤ riesz (ellipsoid d t) 1 E :=
    transported_trace hd t E M _
  rw [Finset.sum_union hdj] at hu
  have hb := S.base_trace hd hL hE h ht ht'
  rw [show 16*C*K^2*r^2*bandUnit d L = 16*C*t^2*L^2*bandUnit d L by
    rw [mul_assoc (16*C) (K^2),← mul_pow,← he,mul_pow]; ring]
  change r * J.card - _ ≤ _
  unfold N at hu
  linarith only [hw,hu,hb]

end BallSpectrum

end DrumShape
