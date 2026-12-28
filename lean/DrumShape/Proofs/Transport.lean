-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.RankReduction
public import DrumShape.Proofs.KyFan
public import DrumShape.Proofs.Trial
public import DrumShape.Proofs.Occupations

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

/-- Nonnegative weights with probability rows, finite column bounds and energy identities.
In the application they arise from squared spectral coefficients of trial functions. -/
structure ExpansionMatrix (e E : ℕ → ℝ) where
  p : ℕ → ℕ → ℝ
  positive : ∀ i j, 0 ≤ p i j
  rows : ∀ i, HasSum (p i) 1
  columns : ∀ s : Finset ℕ, ∀ j, ∑ i ∈ s, p i j ≤ 1
  form : ∀ i, HasSum (fun j => p i j * e j) (E i)

theorem transport_trace {e E : ℕ → ℝ} (M : ExpansionMatrix e E)
    (he : Monotone e) (s : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ i ∈ s, w i ∈ Icc (0:ℝ) 1) (n : ℕ) (hn : ∑ i ∈ s, w i = n) :
    ∑ i ∈ Finset.range n, e i ≤ ∑ i ∈ s, w i * E i := by
  let a : ℕ → ℝ := fun j => ∑ i ∈ s, w i * M.p i j
  have ha : ∀ j, a j ∈ Icc (0:ℝ) 1 := by
    intro j
    constructor
    · exact Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi).1 (M.positive i j)
    · exact (Finset.sum_le_sum fun i hi => mul_le_of_le_one_left
        (M.positive i j) (hw i hi).2).trans (M.columns s j)
  apply ky_fan_sum he ha
  · rw [← hn]
    exact hasSum_sum fun i _ => by simpa only [mul_one] using (M.rows i).mul_left (w i)
  · simp only [a, Finset.sum_mul, mul_assoc]
    exact hasSum_sum fun i _ => (M.form i).mul_left (w i)

/-- Weight `1` for `i < lo` and `occupation` for every `i ≥ lo`. The sums in `takeWeight_sums` use only `0 ≤ i < hi`. -/
def takeWeight (a : ℕ → ℝ) (lo hi n : ℕ) (i : ℕ) :=
  if i < lo then (1 : ℝ)
  else occupation ((n:ℝ)-lo) ((hi-lo:ℕ):ℝ) (margin lo hi n) (a i)

theorem sum_split {lo hi : ℕ} (hle : lo ≤ hi) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range hi, f i =
      (∑ i ∈ Finset.range lo, f i) + ∑ i ∈ Finset.Ico lo hi, f i :=
  (Finset.sum_range_add_sum_Ico f hle).symm

theorem takeWeight_range {a : ℕ → ℝ} {lo hi n : ℕ} (hl : lo < n) (hu : n ≤ hi)
    (ha : ∀ i, |a i| ≤ 1) (i : ℕ) : takeWeight a lo hi n i ∈ Icc (0:ℝ) 1 := by
  unfold takeWeight
  split_ifs
  · exact ⟨zero_le_one,le_rfl⟩
  have hl' : (lo : ℝ) < n := by exact_mod_cast hl
  have hu' : (n : ℝ) ≤ hi := by exact_mod_cast hu
  rw [Nat.cast_sub (by omega : lo ≤ hi)]
  apply occupation_range (by linarith) _ (min_le_left _ _) _ (ha i)
  · exact le_min (by linarith) (by linarith)
  · apply (min_le_right _ _).trans
    linarith

theorem takeWeight_sums {a e : ℕ → ℝ} {lo hi n : ℕ} (hl : lo < n) (hu : n ≤ hi)
    {κ : ℝ} {L : ℝ} (hL : 0 ≤ L) (hc : ∀ i ∈ Finset.Ico lo hi, e i = L)
    (hzero : ∑ i ∈ Finset.Ico lo hi, a i = 0)
    (hprev : ∑ i ∈ Finset.range lo, e i * a i = 0)
    (hsq : κ * (Finset.Ico lo hi).card ≤ ∑ i ∈ Finset.Ico lo hi, (a i)^2) :
    let w := takeWeight a lo hi n
    (∑ i ∈ Finset.range hi, w i) = n ∧
    (∑ i ∈ Finset.range hi, w i * e i) = (∑ i ∈ Finset.range n, e i) ∧
    κ * margin lo hi n * L ≤ ∑ i ∈ Finset.range hi, w i * e i * a i := by
  intro w
  have hlo : (lo : ℝ) < n := by exact_mod_cast hl
  have hhi : (n : ℝ) ≤ hi := by exact_mod_cast hu
  have hp : 0 < (Finset.Ico lo hi).card := by rw [Nat.card_Ico]; omega
  have hr : 0 ≤ margin lo hi n := le_min (by linarith) (by linarith)
  obtain ⟨h1,h2⟩ := occupation_moments _ a ((n:ℝ)-lo) _ κ hp hr hzero hsq
  have hleft : ∀ i ∈ Finset.range lo, w i = 1 :=
    fun i hi' => ite_eq_left (Finset.mem_range.mp hi')
  have hright : ∀ i ∈ Finset.Ico lo hi,
      w i = occupation ((n:ℝ)-lo) (Finset.Ico lo hi).card (margin lo hi n) (a i) := by
    intro i hi'
    simp only [w,takeWeight, Nat.card_Ico, ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hi').1)]
  have hm : ∑ i ∈ Finset.Ico lo hi, w i = (n:ℝ)-lo := (Finset.sum_congr rfl hright).trans h1
  have hsub := hl.le.trans hu
  refine ⟨?_,?_,?_⟩
  · rw [sum_split hsub, Finset.sum_congr rfl hleft, hm]
    simp
  · rw [sum_split hsub, sum_split hl.le]
    congr 1
    · exact Finset.sum_congr rfl fun i hi' => by rw [hleft i hi',one_mul]
    · calc
        _ = ∑ i ∈ Finset.Ico lo hi, w i * L := Finset.sum_congr rfl fun i hi' => by rw [hc i hi']
        _ = ∑ _i ∈ Finset.Ico lo n, L := by
          rw [← Finset.sum_mul, hm, Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub hl.le]
        _ = _ := Finset.sum_congr rfl fun i hi' => (hc i
          (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi').1, (Finset.mem_Ico.mp hi').2.trans_le hu⟩)).symm
  · rw [sum_split hsub, show (∑ i ∈ Finset.range lo, w i * e i * a i) = 0 from
      (Finset.sum_congr rfl fun i hi' => by rw [hleft i hi',one_mul]).trans hprev, zero_add]
    refine (mul_le_mul_of_nonneg_right h2 hL).trans_eq ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi' => by rw [hright i hi',hc i hi']; ring

end DrumShape
