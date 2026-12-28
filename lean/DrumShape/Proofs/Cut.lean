-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Real.Pi.Bounds
public import DrumShape.Proofs.LocalMinMax

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open scoped NNReal

def lowerCut (g : Euc d → ℝ) (c w : ℝ) := {x | g x < c+2*w}
def upperCut (g : Euc d → ℝ) (c w : ℝ) := {x | c-w < g x}
def jump (w : ℝ) := 9 / w^2

variable {U : Set (Euc d)} {g : Euc d → ℝ} {c w E : ℝ}

theorem lowerCut_open (hg : LipschitzWith 1 g) (c w : ℝ) : IsOpen (lowerCut g c w) :=
  isOpen_lt hg.continuous continuous_const

theorem upperCut_open (hg : LipschitzWith 1 g) (c w : ℝ) : IsOpen (upperCut g c w) :=
  isOpen_lt continuous_const hg.continuous

theorem split_count (hd : 1 ≤ d) (hp : SpectralProjection d) (hI : IMS d)
    (hu : IsFiniteVolOpen U) (hg : LipschitzWith 1 g) (c : ℝ) (hw : 0 < w) (hE : 0 < E) :
    dirichletCount U E ≤ dirichletCount (U ∩ lowerCut g c w) (E+jump w) +
      dirichletCount (U ∩ upperCut g c w) (E+jump w) := by
  let K : ℝ≥0 := ⟨2/w,by positivity⟩
  let k := Real.pi / (2*w)
  have hk : 0 < k := by unfold k;positivity
  have hk' : k ≤ (K:ℝ) := by
    change Real.pi / (2*w) ≤ 2/w
    field_simp
    linarith [Real.pi_lt_four]
  let f (x : Euc d) := (g x-c)*k
  have hf : LipschitzWith K f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have hh := hg.dist_le_mul x y
    rw [Real.dist_eq,NNReal.coe_one,one_mul] at hh
    rw [Real.dist_eq,show f x - f y = k*(g x - g y) by unfold f;ring,
      abs_mul,abs_of_pos hk]
    exact mul_le_mul hk' hh (abs_nonneg _) (NNReal.coe_nonneg _)
  let ϕ := fun x => min (max (f x) 0) (Real.pi/2)
  have hϕ : LipschitzWith K ϕ := (hf.max_const 0).min_const _
  have hcos : LipschitzWith K (Real.cos ∘ ϕ) := by
    simpa using Real.lipschitzWith_cos.comp hϕ
  have hsin : LipschitzWith K (Real.sin ∘ ϕ) := by
    simpa using Real.lipschitzWith_sin.comp hϕ
  have hlow : tsupport (Real.cos ∘ ϕ) ⊆ lowerCut g c w := by
    have hs : Function.support (Real.cos ∘ ϕ) ⊆ {x | g x ≤ c+w} := by
      intro x hx
      by_contra h
      have h' : w < g x - c := by change ¬g x ≤ c+w at h;linarith
      have hle : Real.pi/2 ≤ f x := by
        rw [show Real.pi/2 = w*k by unfold k;field_simp]
        exact mul_le_mul_of_nonneg_right h'.le hk.le
      apply hx
      exact (congrArg Real.cos (min_eq_right (hle.trans (le_max_left _ _)))).trans
        Real.cos_pi_div_two
    have hm := closure_minimal hs (isClosed_le hg.continuous continuous_const)
    exact hm.trans fun x hx => lt_of_le_of_lt hx (by linarith : c+w < c+2*w)
  have hhigh : tsupport (Real.sin ∘ ϕ) ⊆ upperCut g c w := by
    have hs : Function.support (Real.sin ∘ ϕ) ⊆ {x | c ≤ g x} := by
      intro x hx
      by_contra h
      have hle : f x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (not_le.mp h).le) hk.le
      apply hx
      simp [ϕ,max_eq_right hle,min_eq_left (half_pos Real.pi_pos).le]
    have hm := closure_minimal hs (isClosed_le continuous_const hg.continuous)
    exact hm.trans fun x hx => lt_of_lt_of_le (sub_lt_self c hw) hx
  refine cut_count hd hp hI hu (lowerCut_open hg _ _) (upperCut_open hg _ _)
    hcos hsin hlow hhigh (fun x => ?_) hE ?_
  · simpa only [Function.comp_apply,add_comm] using Real.sin_sq_add_cos_sq (ϕ x)
  · change E + 2*(2/w)^2 < E+9/w^2
    field_simp
    linarith

end DrumShape
