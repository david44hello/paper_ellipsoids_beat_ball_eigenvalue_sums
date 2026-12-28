-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.DiskCertificate
public import DrumShape.Proofs.DiskBounds

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Asymptotics

/-- Six numbers in the indicated brackets. DiskCount and DiskShift use the
corresponding squared zeros with multiplicities 1, 2, 2, 1, 2, 2. -/
structure DiskLevels where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  ha : a ∈ Ioo (5:ℝ) 6
  hb : b ∈ Ioo (14:ℝ) 15
  hc : c ∈ Ioo (26:ℝ) 27
  hd : d ∈ Ioo (30:ℝ) 31
  he : e ∈ Ioo (40:ℝ) 41
  hf : f ∈ Ioo (49:ℝ) 50

namespace DiskLevels

def quadratic (s : DiskLevels) : ℝ :=
  clusterTerm 0 s.a + 2*clusterTerm 1 s.b + 2*clusterTerm 2 s.c +
    clusterTerm 0 s.d + 2*clusterTerm 3 s.e + 2*clusterTerm 1 s.f

def coeff (s : DiskLevels) (γ E : ℝ) : ℝ :=
  let W := fun x : ℝ => (E - x) ^ (γ - 1)
  (-γ) * (clusterTerm 0 s.a * W s.a + 2*clusterTerm 1 s.b * W s.b +
    2*clusterTerm 2 s.c * W s.c + clusterTerm 0 s.d * W s.d +
    2*clusterTerm 3 s.e * W s.e + 2*clusterTerm 1 s.f * W s.f)

theorem signs (s : DiskLevels) {γ E : ℝ} (hγ : γ ∈ Ioc (0:ℝ) 1) (hE : s.f < E) :
    s.quadratic < -81 ∧ 0 < s.coeff γ E := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := disk_bounds s.ha s.hb s.hc s.hd s.he s.hf
  let W := fun x : ℝ => (E - x) ^ (γ - 1)
  have hm {x y : ℝ} (hxy : x ≤ y) (hy : y < E) : W x ≤ W y :=
    Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hy) (sub_le_sub_left hxy E) (sub_nonpos.mpr hγ.2)
  have hab : s.a < s.b := by linarith [s.ha.2,s.hb.1]
  have hbc : s.b < s.c := by linarith [s.hb.2,s.hc.1]
  have hcd : s.c < s.d := by linarith [s.hc.2,s.hd.1]
  have hde : s.d < s.e := by linarith [s.hd.2,s.he.1]
  have hef : s.e < s.f := by linarith [s.he.2,s.hf.1]
  have he := hef.trans hE
  have hd := hde.trans he
  have hc := hcd.trans hd
  have hb := hbc.trans hc
  have hpos : 0 < W s.a := Real.rpow_pos_of_pos (sub_pos.mpr (hab.trans hb)) _
  have res := weighted_tail h1 h2 h3 h4 h5 h6 hpos (hm hab.le hb)
    (hm hbc.le hc) (hm hcd.le hd) (hm hde.le he) (hm hef.le hE)
  exact ⟨res.1, mul_pos_of_neg_of_neg (neg_neg_of_pos hγ.1) res.2⟩

theorem quadratic_bound (s : DiskLevels) : s.quadratic < -81 :=
  (s.signs (γ := 1) ⟨one_pos,le_rfl⟩ s.hf.2).1

end DiskLevels

/-- A quadratic leading coefficient of fixed sign dominates a cubic error,
on both sides of the origin. -/
theorem cubic_remainder {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (h : (fun t => f t - a*t^2) =O[𝓝 0] (fun t : ℝ => t^3)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < f t := by
  obtain ⟨C,hC,hO⟩ := h.exists_pos
  have hb := hO.bound
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), C * |t| < a := by
    have hh : ContinuousAt (fun t : ℝ => C * |t|) 0 := by fun_prop
    exact hh.eventually (gt_mem_nhds (by simpa using ha))
  filter_upwards [hb.filter_mono nhdsWithin_le_nhds, hsmall.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht hct hn
  have hne : t ≠ 0 := hn
  simp only [Real.norm_eq_abs,abs_pow] at ht
  have hsq : 0 < t^2 := sq_pos_of_ne_zero hne
  have hr : |t|^3 = |t| * t^2 := by rw [pow_succ, sq_abs, mul_comm]
  rw [hr, ← mul_assoc] at ht
  have hlt := lt_of_le_of_lt ((neg_le_abs _).trans ht) (mul_lt_mul_of_pos_right hct hsq)
  linarith

end DrumShape
