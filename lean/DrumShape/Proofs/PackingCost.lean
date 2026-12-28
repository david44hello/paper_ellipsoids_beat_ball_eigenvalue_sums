-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.CubeShell

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

theorem packing_cost {ι : Type} [Fintype ι] {B : Set (Euc d)}
    (hb : volume B ≠ ⊤) (A : ι → Set (Euc d)) (hm : ∀ i, MeasurableSet (A i))
    (hsub : ∀ i, A i ⊆ B) (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    {g : Euc d → ℝ} (hi : IntegrableOn g B) (hpos : 0 ≤ ∫ x in B, g x)
    {M v b : ℝ} (hM : ∀ x, g x ≤ M)
    (hvol : ∀ i, vol (A i) = b) (hcost : ∀ i, (∫ x in A i, g x) ≤ v) :
    0 ≤ (Fintype.card ι : ℝ) * v + (vol B - (Fintype.card ι : ℝ) * b) * M := by
  classical
  have hc : IntegrableOn (fun _ : Euc d => M) B := integrableOn_const hb
  let F : Euc d → ℝ := fun x => M - g x
  let U : Set (Euc d) := ⋃ i, A i
  have hUsub : U ⊆ B := iUnion_subset hsub
  have hFi : IntegrableOn F B := hc.sub hi
  have hUi : IntegrableOn F U := hFi.mono_set hUsub
  have hFnonneg : ∀ x, 0 ≤ F x := fun x => sub_nonneg.mpr (hM x)
  have hsum :
      (∫ x in U, F x) = ∑ i, ∫ x in A i, F x := by
    dsimp only [U]
    simpa only [tsum_fintype] using (integral_iUnion hm hdis hUi)
  have hmono : (∫ x in U, F x) ≤ ∫ x in B, F x := by
    exact setIntegral_mono_set hFi (Eventually.of_forall hFnonneg)
      (Eventually.of_forall fun _ hx => hUsub hx)
  have hAi (i : ι) :
      (∫ x in A i, F x) = b * M - ∫ x in A i, g x := by
    change (∫ x in A i, (M - g x)) = _
    rw [integral_sub (hc.mono_set (hsub i)) (hi.mono_set (hsub i)),
      setIntegral_const]
    change vol (A i) * M - (∫ x in A i, g x) =
      b * M - (∫ x in A i, g x)
    rw [hvol i]
  have hFB :
      (∫ x in B, F x) = vol B * M - ∫ x in B, g x := by
    change (∫ x in B, (M - g x)) = _
    rw [integral_sub hc hi, setIntegral_const]
    rfl
  have htotal :
      (Fintype.card ι : ℝ) * (b * M - v) ≤
        vol B * M - ∫ x in B, g x := by
    calc
      (Fintype.card ι : ℝ) * (b * M - v)
          = ∑ i : ι, (b * M - v) := by simp [mul_sub]
      _ ≤ ∑ i, ∫ x in A i, F x := by
        apply Finset.sum_le_sum
        intro i _
        rw [hAi i]
        linarith [hcost i]
      _ = ∫ x in U, F x := hsum.symm
      _ ≤ ∫ x in B, F x := hmono
      _ = vol B * M - ∫ x in B, g x := hFB
  nlinarith only [hpos, htotal]

theorem packing_limit {a M v : ℝ} (ha : 0 < a)
    (h : ∀ n : ℕ, 1 ≤ n → 0 ≤ (n:ℝ)^d * v +
      (vol (box d (((n:ℝ)+2)*a)) - (n:ℝ)^d * (2*a)^d) * M) :
    0 ≤ v := by
  have hInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hratio :
      Tendsto (fun n : ℕ => (1 + 2 * (n : ℝ)⁻¹) * (2 * a))
        atTop (𝓝 (2 * a)) := by
    simpa only [mul_zero, add_zero, one_mul] using
      ((tendsto_const_nhds.add (tendsto_const_nhds.mul hInv)).mul
        tendsto_const_nhds :
        Tendsto (fun n : ℕ => (1 + 2 * (n : ℝ)⁻¹) * (2 * a))
          atTop (𝓝 ((1 + 2 * (0 : ℝ)) * (2 * a))))
  have hlim :
      Tendsto
        (fun n : ℕ =>
          v + (((1 + 2 * (n : ℝ)⁻¹) * (2 * a)) ^ d - (2 * a) ^ d) * M)
        atTop (𝓝 v) := by
    simpa only [sub_self, zero_mul, add_zero] using
      (tendsto_const_nhds.add
        (((hratio.pow d).sub tendsto_const_nhds).mul tendsto_const_nhds) :
        Tendsto
          (fun n : ℕ =>
            v + (((1 + 2 * (n : ℝ)⁻¹) * (2 * a)) ^ d - (2 * a) ^ d) * M)
          atTop (𝓝 (v + ((2 * a) ^ d - (2 * a) ^ d) * M)))
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hnpos : (0 : ℝ) < n := by
    exact_mod_cast (show 0 < n by omega)
  have hnonneg := h n hn
  rw [box_volume d (by positivity : 0 < ((n : ℝ) + 2) * a)] at hnonneg
  have hbase :
      (n : ℝ) * ((1 + 2 * (n : ℝ)⁻¹) * (2 * a)) =
        2 * (((n : ℝ) + 2) * a) := by
    field_simp
  have hid :
      (n : ℝ) ^ d *
          (v + (((1 + 2 * (n : ℝ)⁻¹) * (2 * a)) ^ d - (2 * a) ^ d) * M) =
        (n : ℝ) ^ d * v +
          ((2 * (((n : ℝ) + 2) * a)) ^ d - (n : ℝ) ^ d * (2 * a) ^ d) * M := by
    calc
      _ = (n : ℝ) ^ d * v +
          (((n : ℝ) * ((1 + 2 * (n : ℝ)⁻¹) * (2 * a))) ^ d -
            (n : ℝ) ^ d * (2 * a) ^ d) * M := by
        simp only [mul_pow]
        ring
      _ = _ := by rw [hbase]
  rw [← hid] at hnonneg
  exact (mul_nonneg_iff_of_pos_left (pow_pos hnpos d)).mp hnonneg

end DrumShape
