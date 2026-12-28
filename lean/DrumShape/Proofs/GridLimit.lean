-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.CellValue

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

def fit (R B a q : ℝ) : ℕ := ⌊(R-B)*q/a⌋₊ - 3

private lemma fit_argument_large {a q : ℝ} (ha : 0 < a) (hq : 0 < q)
    (B : ℝ) :
    ∀ᶠ R : ℝ in atTop, 4 ≤ (R-B)*q/a := by
  filter_upwards [eventually_ge_atTop (B + 4*a/q)] with R hR
  apply (le_div_iff₀ ha).2
  apply (div_le_iff₀ hq).1
  linarith

private lemma fit_cast_bounds {R B a q : ℝ} (hx : 4 ≤ (R-B)*q/a) :
    1 ≤ fit R B a q ∧
      (R-B)*q/a - 4 ≤ (fit R B a q : ℝ) ∧
      (fit R B a q : ℝ) ≤ (R-B)*q/a - 3 := by
  have hlt : (R-B)*q/a < (⌊(R-B)*q/a⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hn : 4 ≤ ⌊(R-B)*q/a⌋₊ := by
    by_contra h
    have hnat : ⌊(R-B)*q/a⌋₊ ≤ 3 := by omega
    have hreal : (⌊(R-B)*q/a⌋₊ : ℝ) ≤ 3 := by
      exact_mod_cast hnat
    linarith
  have hle : (⌊(R-B)*q/a⌋₊ : ℝ) ≤ (R-B)*q/a :=
    Nat.floor_le (by linarith)
  have hcast :
      (fit R B a q : ℝ) = (⌊(R-B)*q/a⌋₊ : ℝ) - 3 := by
    simp only [fit,
      Nat.cast_sub (show 3 ≤ ⌊(R-B)*q/a⌋₊ by omega), Nat.cast_ofNat]
  refine ⟨?_, ?_, ?_⟩
  · change 1 ≤ ⌊(R-B)*q/a⌋₊ - 3
    omega
  · rw [hcast]
    linarith
  · rw [hcast]
    linarith

private lemma fit_affine_limit {a : ℝ} (ha : 0 < a) (B q k : ℝ) :
    Tendsto (fun R : ℝ => ((R-B)*q/a - k) / R)
      atTop (𝓝 (q/a)) := by
  have hzero :
      Tendsto (fun R : ℝ => (B*q/a + k) / R) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hconst :
      Tendsto (fun _ : ℝ => q/a) atTop (𝓝 (q/a)) :=
    tendsto_const_nhds
  have hlim := hconst.sub hzero
  simp only [sub_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  field_simp
  ring

theorem fit_margin {a q : ℝ} (ha : 0 < a) (hq : 0 < q) (B : ℝ) :
    ∀ᶠ R : ℝ in atTop, 1 ≤ fit R B a q ∧ ((fit R B a q : ℝ)+2)*a < (R-B)*q := by
  filter_upwards [fit_argument_large ha hq B] with R hx
  obtain ⟨hpos, _, hu⟩ := fit_cast_bounds hx
  refine ⟨hpos, ?_⟩
  apply (lt_div_iff₀ ha).1
  linarith

theorem fit_density {a q : ℝ} (ha : 0 < a) (hq : 0 < q) (B : ℝ) :
    Tendsto (fun R : ℝ => (fit R B a q : ℝ) / R) atTop (𝓝 (q/a)) := by
  have hl := fit_affine_limit ha B q 4
  have hu :
      Tendsto (fun R : ℝ => ((R-B)*q/a) / R) atTop (𝓝 (q/a)) := by
    simpa only [sub_zero] using fit_affine_limit ha B q 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards
      [fit_argument_large ha hq B, eventually_gt_atTop (0 : ℝ)] with R hx hR
    exact div_le_div_of_nonneg_right (fit_cast_bounds hx).2.1 hR.le
  · filter_upwards
      [fit_argument_large ha hq B, eventually_gt_atTop (0 : ℝ)] with R hx hR
    have hb := (fit_cast_bounds hx).2.2
    exact div_le_div_of_nonneg_right
      (show (fit R B a q : ℝ) ≤ (R-B)*q/a by linarith) hR.le

theorem fit_area {ι : Type} [Fintype ι] (q : ι → ℝ) (hq : ∀ i, 0 < q i)
    (d : ℕ) {a : ℝ} (ha : 0 < a) (B : ℝ) :
    Tendsto (fun R : ℝ => (∑ i, ((fit R B a (q i) : ℝ) / R)^(d-1) * faceArea d a))
      atTop (𝓝 (∑ i, faceArea d (q i))) := by
  classical
  have hscale (i : ι) :
      (q i / a)^(d-1) * faceArea d a = faceArea d (q i) := by
    dsimp only [faceArea]
    rw [← mul_pow]
    congr 1
    field_simp
  have hi (i : ι) :
      Tendsto
        (fun R : ℝ => ((fit R B a (q i) : ℝ) / R)^(d-1) * faceArea d a)
        atTop (𝓝 (faceArea d (q i))) := by
    have h := ((fit_density ha (hq i) B).pow (d-1)).mul
      (tendsto_const_nhds :
        Tendsto (fun _ : ℝ => faceArea d a) atTop (𝓝 (faceArea d a)))
    simpa only [hscale i] using h
  have hsum (s : Finset ι) :
      Tendsto
        (fun R : ℝ => ∑ i ∈ s,
          ((fit R B a (q i) : ℝ) / R)^(d-1) * faceArea d a)
        atTop (𝓝 (∑ i ∈ s, faceArea d (q i))) := by
    induction s using Finset.induction_on with
    | empty =>
        simpa only [Finset.sum_empty] using
          (tendsto_const_nhds :
            Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0))
    | @insert i s his ih =>
        simpa only [Finset.sum_insert his] using (hi i).add ih
  exact hsum Finset.univ

end DrumShape
