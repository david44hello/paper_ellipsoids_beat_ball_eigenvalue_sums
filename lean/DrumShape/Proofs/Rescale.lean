-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.CellValue

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

theorem surface_inverse (hd : 2 ≤ d) {R : ℝ} (hr : 0 < R) :
    R^(1-(d:ℝ)) = (R^(d-1))⁻¹ := by
  have he : 1-(d:ℝ) = -((d-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
    ring
  rw [he,Real.rpow_neg hr.le,Real.rpow_natCast]

theorem scale_face (hd : 2 ≤ d) {R : ℝ} (hr : 0 < R) (r : ℝ) :
    R^(1-(d:ℝ)) * faceArea d (r*R) = faceArea d r := by
  unfold faceArea
  rw [surface_inverse hd hr,← mul_assoc,mul_pow,mul_left_comm,inv_mul_cancel₀
    (pow_ne_zero _ hr.ne'),mul_one]

theorem scale_edge (hd : 2 ≤ d) {R : ℝ} (hr : 0 < R) (r : ℝ) :
    R^(1-(d:ℝ)) * (2*(r*R))^(d-2) = (2*r)^(d-2) / R := by
  rw [surface_inverse hd hr,show d-1=d-2+1 by omega,pow_succ,← mul_assoc,mul_pow]
  field_simp

theorem scale_volume {R : ℝ} (hr : 0 < R) (d : ℕ) : R^(1-(d:ℝ)) * R^d = R := by
  rw [Real.rpow_sub hr,Real.rpow_one,Real.rpow_natCast,div_mul_cancel₀ _ (pow_pos hr d).ne']

theorem rescale_layer (hd : 2 ≤ d) {R r s t a b w e k V M size L cost : ℝ}
    (hR : 0 < R) (hs : 0 < s) (ht : s < t) (hr : t < r) (hw : 1 ≤ w)
    (ha : a ∈ Ioc (s*R) (t*R)) (hb : 0 ≤ b) (he : 0 ≤ e) (hk : 0 ≤ k)
    (hcost : b * faceArea d a - e * faceArea d a - k*w*(2*a)^(d-2) - L ≤ cost)
    (hlayer : L ≤ 5*w * (2*V + R^d*M*size) / (t*R-s*R)) :
    b * faceArea d s - e * faceArea d r - k*w*(2*r)^(d-2)/R -
      5*w/(t-s) * (2*(R^(1-(d:ℝ))*V)/R + M*size) ≤ R^(1-(d:ℝ))*cost := by
  have ha0 : 0 < a := (mul_pos hs hR).trans ha.1
  have ha1 : a ≤ r*R := ha.2.trans (mul_le_mul_of_nonneg_right hr.le hR.le)
  have h1 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : 0 ≤ 2*(s*R)) (by linarith [ha.1] : 2*(s*R) ≤ 2*a)
      (d-1)) hb
  have h2 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : 0 ≤ 2*a) (by linarith : 2*a ≤ 2*(r*R)) (d-1)) he
  have h3 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : 0 ≤ 2*a) (by linarith : 2*a ≤ 2*(r*R)) (d-2))
    (mul_nonneg hk (zero_le_one.trans hw))
  have hreach : b * faceArea d (s*R) - e * faceArea d (r*R) - k*w*(2*(r*R))^(d-2) -
      5*w * (2*V + R^d*M*size) / (t*R-s*R) ≤ cost :=
    (sub_le_sub (sub_le_sub (sub_le_sub h1 h2) h3) hlayer).trans hcost
  let Z := R^(1-(d:ℝ))
  have hsR : Z * (5*w * (2*V + R^d*M*size) / (t*R-s*R)) =
      5*w/(t-s) * (2*(Z*V)/R + M*size) := by
    have hZ : Z * R^d = R := scale_volume hR _
    have hts := sub_pos.mpr ht
    rw [← sub_mul]
    field_simp
    linarith only [congrArg (fun x => x*M*size) hZ]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hreach (Real.rpow_nonneg hR.le _))
  rw [mul_sub,mul_sub,mul_sub,hsR,mul_left_comm _ b,mul_left_comm _ e,
    mul_left_comm _ (k*w),scale_face hd hR,scale_face hd hR,scale_edge hd hR]
  exact le_of_eq (by ring)

end DrumShape
