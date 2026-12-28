-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import Drum.Proofs.Variational

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

def roundDisk (r : ℝ) (y : Euc 2) := translateSet (dilateSet r (ball 2)) y

theorem roundDisk_open (r : ℝ) (y : Euc 2) : IsOpen (roundDisk r y) := by
  let f : Euc 2 → Euc 2 := fun x => r⁻¹ • (x-y)
  have hf : Continuous f := by unfold f; fun_prop
  change IsOpen (f ⁻¹' Metric.ball (0 : Euc 2) 1)
  exact IsOpen.preimage hf Metric.isOpen_ball

theorem roundDisk_ne (r : ℝ) (y : Euc 2) : (roundDisk r y).Nonempty := by
  refine ⟨y,?_⟩
  change r⁻¹ • (y-y) ∈ ball 2
  simpa [ball] using (Metric.mem_ball_self (x := (0 : Euc 2)) zero_lt_one)

theorem roundDisk_eigen {r : ℝ} (hr : 0 < r) (y : Euc 2) (k : ℕ) :
    dirichletEig (roundDisk r y) k = r ^ (-2:ℤ) * dirichletEig (ball 2) k := by
  unfold dirichletEig roundDisk
  rw [dirichletEig0_translateSet, dirichletEig0_dilateSet hr]

theorem radii_for_gap {E : ℝ} (hE : TenthGap (ball 2) E) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ y : Euc 2,
      dirichletEig (roundDisk (1-δ) y) 10 < E ∧ E < dirichletEig (roundDisk (1+δ) y) 11 := by
  have hc : ContinuousAt (fun δ : ℝ => (1-δ)^(-2:ℤ) * dirichletEig (ball 2) 10) 0 := by
    fun_prop (disch := norm_num)
  have hc' : ContinuousAt (fun δ : ℝ => (1+δ)^(-2:ℤ) * dirichletEig (ball 2) 11) 0 := by
    fun_prop (disch := norm_num)
  have hl := hc.eventually (gt_mem_nhds (a := E) (by simpa using hE.1))
  have hu := hc'.eventually (lt_mem_nhds (a := E) (by simpa using hE.2))
  have hs : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < 1 ∧
      (1-δ)^(-2:ℤ) * dirichletEig (ball 2) 10 < E ∧
      E < (1+δ)^(-2:ℤ) * dirichletEig (ball 2) 11 := by
    filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds zero_lt_one : Iio (1:ℝ) ∈ 𝓝 0)
      |>.filter_mono nhdsWithin_le_nhds, hl.filter_mono nhdsWithin_le_nhds,
      hu.filter_mono nhdsWithin_le_nhds] with δ hδ hδ' h1 h2
    exact ⟨hδ,hδ',h1,h2⟩
  obtain ⟨δ,hδ,hδ',h1,h2⟩ := hs.exists
  refine ⟨δ,hδ,hδ',fun y => ?_⟩
  rw [roundDisk_eigen (sub_pos.mpr hδ'), roundDisk_eigen (by linarith : 0 < 1+δ)]
  exact ⟨h1,h2⟩

theorem gap_by_inclusion {E r R : ℝ} {y : Euc 2} {U : Set (Euc 2)}
    (ho : IsOpen U) (hin : roundDisk r y ⊆ U) (hout : U ⊆ roundDisk R y)
    (he : dirichletEig (roundDisk r y) 10 < E ∧ E < dirichletEig (roundDisk R y) 11) :
    TenthGap U E :=
  ⟨lt_of_le_of_lt (dirichletEig0_anti_domain (by decide) (roundDisk_open r y)
      (roundDisk_ne r y) hin _) he.1,
    lt_of_lt_of_le he.2 (dirichletEig0_anti_domain (by decide) ho
      ((roundDisk_ne r y).mono hin) hout _)⟩

/-- Uniform closeness of convex sets of fixed area and nearly minimal perimeter. -/
def ConvexStability : Prop :=
  ∀ δ ∈ Ioo (0:ℝ) 1, ∃ η : ℝ, 0 < η ∧ ∀ U : Set (Euc 2), IsOpen U →
    Convex ℝ U → Bornology.IsBounded U → volume U = ENNReal.ofReal Real.pi →
    perimeter U < ENNReal.ofReal (2*Real.pi + η) →
    ∃ y, roundDisk (1-δ) y ⊆ U ∧ U ⊆ roundDisk (1+δ) y

theorem flow_open {U : Set (Euc 2)} {T s : ℝ} {D : ℝ → Set (Euc 2)}
    (h : CurveFlow U T D) (hs : s ∈ Icc 0 T) : IsOpen (D s) := by
  obtain ⟨_,f,hf⟩ := h
  obtain ⟨he,_,_,_,hw⟩ := hf s hs
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  by_cases hi : x ∈ interior (D s)
  · exact mem_interior_iff_mem_nhds.mp hi
  have hx' : x ∈ frontier (D s) := ⟨subset_closure hx,hi⟩
  have hc : ContinuousAt (fun y => f (s,y)) x :=
    (hw x hx').1.continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)
  rw [he] at hx ⊢
  exact hc (gt_mem_nhds (show f (s,x) < 0 from hx))

theorem flow_gap (hconv : ConvexStability)
    (hper : ∀ (U : Set (Euc 2)) (T : ℝ), 0 < T → ∀ D, CurveFlow U T D →
      ∀ s ∈ Icc 0 T, perimeter (D s) ≤ perimeter U)
    (ha : ∀ᶠ t in 𝓝 0, volume (disk t) = ENNReal.ofReal Real.pi)
    (hp : Tendsto (fun t => perimeter (disk t)) (𝓝 0) (𝓝 (ENNReal.ofReal (2*Real.pi))))
    {E : ℝ} (hE : TenthGap (ball 2) E) :
    ∀ᶠ t in 𝓝 0, ∀ T : ℝ, 0 < T → ∀ D, CurveFlow (disk t) T D →
      ∀ s ∈ Icc 0 T, TenthGap (D s) E := by
  obtain ⟨δ,hδ,hδ',hr⟩ := radii_for_gap hE
  obtain ⟨η,hη,hgood⟩ := hconv δ ⟨hδ,hδ'⟩
  have he : ENNReal.ofReal (2*Real.pi) < ENNReal.ofReal (2*Real.pi + η) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  filter_upwards [ha,hp.eventually (gt_mem_nhds he)] with t ht ht' T hT D hD s hs
  have ho := flow_open hD hs
  obtain ⟨f,hf⟩ := hD.2
  obtain ⟨_,hc,hb,hv,_⟩ := hf s hs
  obtain ⟨y,hin,hout⟩ := hgood (D s) ho hc hb (hv.trans ht)
    ((hper _ T hT _ hD s hs).trans_lt ht')
  exact gap_by_inclusion ho hin hout (hr y)

end DrumShape
