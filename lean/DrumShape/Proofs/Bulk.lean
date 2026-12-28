-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.BoundaryData
public import DrumShape.Proofs.Doubling
public import DrumShape.Proofs.Singular

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

variable {p P N μ : Measure (Euc d)} {b : ℝ} {E : Set (Euc d)} {i : Fin d}

def RelativeCubeIso (E : Set (Euc d)) (p : Measure (Euc d)) :=
  ∃ K : ℝ, 0 < K ∧ ∀ z : Euc d, ∀ r : ℝ, 0 < r →
    ∃ H : Set (Euc d), (H = ∅ ∨ H = univ) ∧
      miss E H (plain z r) ≤ K * r * p.real (plain z r) ∧
      miss E H (plain z r) ≤ K * (p.real (plain z r)) ^ ((d:ℝ) / ((d-1:ℕ):ℝ))

/-- Optimize the joining width after taking the large-domain limit.
This bounds the entire negative error by a multiple of local perimeter. -/
theorem bulk_control (hd : 2 ≤ d) (hiso : RelativeCubeIso E p)
    (h : CubeEstimates P N E i b) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    ∃ L : ℝ, 0 < L ∧ ∀ z : Euc d, ∀ r : ℝ, 0 < r →
      N.real (plain z (u*r)) ≤ P.real (plain z r) + L * p.real (plain z r) := by
  obtain ⟨K,hK,hiso⟩ := hiso
  obtain ⟨C,c,hC,hc,hbulk⟩ := h.bulk u hu
  let D := max K C
  have hD : 0 < D := hK.trans_le (le_max_left _ _)
  obtain ⟨L,hL,hopt⟩ := singular_density_scalar hd hD hc
  refine ⟨L,hL,fun z r hr => ?_⟩
  obtain ⟨H,hh,h1,h2⟩ := hiso z r hr
  have hp : 0 ≤ p.real (plain z r) := measureReal_nonneg
  have hm : 0 ≤ miss E H (plain z r) := ENNReal.toReal_nonneg
  have hdom := hopt (P.real (plain z r) - N.real (plain z (u*r)))
    (p.real (plain z r)) r (miss E H (plain z r)) hp hr hm
  have hK' : K ≤ D := le_max_left _ _
  have hC' : C ≤ D := le_max_right _ _
  have hjoin : ∀ w : ℝ, 1 ≤ w →
      -(D * (Real.exp (-c*w^2) * r^(d-1) + w/r * miss E H (plain z r))) ≤
        P.real (plain z r) - N.real (plain z (u*r)) := by
    intro w hw
    have : 0 < w := by linarith
    exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_right hC' (by positivity)))
      (hbulk z r hr H hh w hw)
  have hfinal := hdom hjoin
    (h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK' hr.le) hp))
    (h2.trans (mul_le_mul_of_nonneg_right hK' (Real.rpow_nonneg hp _)))
  linarith only [hfinal]

/-- The denominator for differentiation contains the entire negative
limit and the target perimeter multiple. -/
def referenceMass (N p : Measure (Euc d)) (b : ℝ) : Measure (Euc d) :=
  N + b.toNNReal • p

instance [IsFiniteMeasure N] [IsFiniteMeasure p] : IsFiniteMeasure (referenceMass N p b) := by
  unfold referenceMass
  infer_instance

theorem reference_apply [IsFiniteMeasure N] [IsFiniteMeasure p] (hb : 0 < b)
    (S : Set (Euc d)) : (referenceMass N p b).real S = N.real S + b * p.real S := by
  rw [referenceMass,measureReal_add_apply,measureReal_nnreal_smul_apply,Real.coe_toNNReal _ hb.le]

theorem bulk_reference [IsFiniteMeasure N] [IsFiniteMeasure p]
    (hd : 2 ≤ d) (hiso : RelativeCubeIso E p) (hb : 0 < b)
    (h : CubeEstimates P N E i b) (z : Euc d) (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) :
    ∃ L : ℝ, ∀ r : ℝ, 0 < r →
      (referenceMass N p b).real (plain z (u*r)) ≤ P.real (plain z r) + L * p.real (plain z r) := by
  obtain ⟨L,_,hh⟩ := bulk_control hd hiso h hu
  refine ⟨L+b,fun r hr => ?_⟩
  have hs : plain z (u*r) ⊆ plain z r := cube_mono _ _
    (mul_le_of_le_one_left hr.le hu.2.le)
  have hle := mul_le_mul_of_nonneg_left (measureReal_mono hs (measure_ne_top p _)) hb.le
  rw [reference_apply hb]
  linarith only [hh z r hr, hle]

theorem mass_doubling (hdiff : MeasureDifferentiation d) [IsFiniteMeasure μ] :
    ∀ᵐ z ∂μ, ∀ u ∈ Ioo (0:ℝ) 1, ∀ q ∈ Ioo (0:ℝ) (u^d),
      ∃ᶠ r in 𝓝[>] (0:ℝ), q * μ.real (plain z r) ≤ μ.real (plain z (u*r)) := by
  filter_upwards [hdiff volume μ inferInstance inferInstance] with z hz
  let C := derivAt volume μ z + 1
  have hc : 0 < C := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg one_pos
  have hbound : ∀ᶠ r in 𝓝[>] (0:ℝ), r^d ≤ C * μ.real (plain z r) := by
    have hu := hz.2.1.eventually (gt_mem_nhds (lt_add_one (derivAt volume μ z)))
    filter_upwards [self_mem_nhdsWithin, hz.1,hu] with r (hr : 0 < r) hp hvol
    refine (pow_le_pow_left₀ hr.le (show r ≤ 2*r by linarith) d).trans ?_
    rw [← plain_volume z hr]
    exact ((div_lt_iff₀ hp).mp hvol).le
  exact fun u hu q hq => frequent_doubling hc hu hq.1 hq.2 hbound

end DrumShape
