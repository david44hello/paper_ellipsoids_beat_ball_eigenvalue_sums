-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.Threshold
public import DrumShape.Proofs.Records

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

variable {p q M : ℝ} {f : ℝ → ℝ}

def weight (p x : ℝ) := (1-x)^(p-1)
def mix (f : ℝ → ℝ) (p : ℝ) := p * ∫ x in Ioo (0:ℝ) 1, weight p x * f x

theorem weight_integral (hp : 0 < p) :
    IntegrableOn (weight p) (Ioo 0 1) ∧ (∫ x in Ioo (0:ℝ) 1, weight p x) = 1/p := by
  have hi := Records.intervalIntegrable_beta_scaled one_pos hp one_pos
  simp only [sub_self,Real.rpow_zero,one_mul] at hi
  constructor
  · exact (show IntegrableOn (weight p) (Ioc 0 1) volume from hi.1).mono_set Ioo_subset_Ioc_self
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  unfold weight
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ => u^(p-1)) 1,sub_self,sub_zero,
    integral_rpow (Or.inl (by linarith)),sub_add_cancel,Real.zero_rpow hp.ne',Real.one_rpow,sub_zero]

theorem mix_bound (hp : 0 < p) (hb : ∀ x ∈ Ioo (0:ℝ) 1, |f x| ≤ M)
    (hi : IntegrableOn (fun x => weight p x * f x) (Ioo 0 1)) :
    |mix f p| ≤ M := by
  obtain ⟨hw,hw'⟩ := weight_integral hp
  unfold mix
  rw [abs_mul,abs_of_pos hp]
  calc
    _ ≤ p * ∫ x in Ioo (0:ℝ) 1, |weight p x * f x| :=
      mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hp.le
    _ ≤ p * ∫ x in Ioo (0:ℝ) 1, weight p x * M := by
      refine mul_le_mul_of_nonneg_left (setIntegral_mono_on hi.abs (hw.mul_const M)
        measurableSet_Ioo ?_) hp.le
      intro x hx
      have hw0 : 0 ≤ weight p x := Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _
      rw [abs_mul,abs_of_nonneg hw0]
      exact mul_le_mul_of_nonneg_left (hb x hx) hw0
    _ = M := by rw [integral_mul_const,hw']; field_simp

theorem mix_cross (hp : 0 < p) (hpq : p ≤ q)
    (hb : ∀ x ∈ Ioo (0:ℝ) 1, |f x| ≤ M)
    (hi : IntegrableOn (fun x => weight p x * f x) (Ioo 0 1))
    (hj : IntegrableOn (fun x => weight q x * f x) (Ioo 0 1)) :
    |q*mix f p - p*mix f q| ≤ (q-p)*M := by
  have hq := hp.trans_le hpq
  obtain ⟨hw,hw'⟩ := weight_integral hp
  obtain ⟨hv,hv'⟩ := weight_integral hq
  have he : q*mix f p - p*mix f q = (p*q) *
      ∫ x in Ioo (0:ℝ) 1, weight p x * f x - weight q x * f x := by
    unfold mix
    rw [integral_sub hi hj]
    ring
  rw [he,abs_mul,abs_of_pos (mul_pos hp hq)]
  calc
    _ ≤ p*q * ∫ x in Ioo (0:ℝ) 1, |weight p x * f x - weight q x * f x| :=
      mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (mul_pos hp hq).le
    _ ≤ p*q * ∫ x in Ioo (0:ℝ) 1, (weight p x - weight q x)*M := by
      refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (hi.sub hj).abs
        ((hw.sub hv).mul_const _) measurableSet_Ioo ?_) (mul_pos hp hq).le
      intro x hx
      have hle : weight q x ≤ weight p x :=
        Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hx.2) (sub_le_self _ hx.1.le)
          (sub_le_sub_right hpq _)
      rw [← sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hle)]
      exact mul_le_mul_of_nonneg_left (hb x hx) (sub_nonneg.mpr hle)
    _ = _ := by
      rw [integral_mul_const,integral_sub hw hv,hw',hv']
      field_simp
      <;> ring

theorem mix_lipschitz (hp : 0 < p) (hq : 0 < q)
    (hb : ∀ x ∈ Ioo (0:ℝ) 1, |f x| ≤ M)
    (hi : IntegrableOn (fun x => weight p x * f x) (Ioo 0 1))
    (hj : IntegrableOn (fun x => weight q x * f x) (Ioo 0 1)) :
    p * |mix f q - mix f p| ≤ 2*|q-p| * M := by
  have hc : |q*mix f p - p*mix f q| ≤ |q-p| * M := by
    rcases le_total p q with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact mix_cross hp h hb hi hj
    rw [abs_sub_comm, abs_sub_comm q p, abs_of_nonneg (sub_nonneg.mpr h)]
    exact mix_cross hq h hb hj hi
  calc
    _ = |(q-p)*mix f p - (q*mix f p-p*mix f q)| := by
      rw [show (q-p)*mix f p - (q*mix f p-p*mix f q) =
        p*(mix f q - mix f p) by ring, abs_mul, abs_of_pos hp]
    _ ≤ |(q-p)*mix f p| + |q*mix f p-p*mix f q| := abs_sub _ _
    _ ≤ |q-p| * M + |q-p| * M := by
      rw [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (mix_bound hp hb hi) (abs_nonneg _)) hc
    _ = _ := by ring

end DrumShape
