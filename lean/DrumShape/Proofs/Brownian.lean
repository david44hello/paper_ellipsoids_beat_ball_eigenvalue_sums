-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.Bridge

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open scoped ContDiff

open PaperLib.RiemannianGeometry TauCeti TauCeti.Manifold HeatDomain
open scoped Manifold

variable {U : Set (Euc d)} {t : ℝ}

def heatOn (U : Set (Euc d)) (x y : Euc d) (t : ℝ) := kernel U t x y

theorem positive_fundamental (h : RegularData U) : Fundamental U (heatOn U) := by
  have he : heatOn U = domainHeatKernel (𝓡 d) h.rank h.opens h.nonempty h.compact := by
    funext x y t
    rw [heatOn,kernel_of_bounded h.isOpen h.bounded,stage_eq h]
  have hs := contMDiffOn_domainHeatKernel (𝓡 d) h.rank h.opens h.nonempty h.compact
  rw [← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod] at hs
  erw [chartedSpaceSelf_prod, chartedSpaceSelf_prod, contMDiffOn_iff_contDiffOn] at hs
  rw [he]
  refine ⟨hs,?_,?_⟩
  · intro x hx y hy s hpos
    refine ⟨domainHeatKernel_nonneg _ _ _ _ _ _ _ _,domainHeatKernel_symm _ _ _ _ _ _ _ _,?_⟩
    refine (deriv_domainHeatKernel_eq_laplaceBeltrami (𝓡 d) h.rank h.opens h.nonempty
      h.compact hx hy hpos).trans ?_
    apply laplaceBeltrami_eq_laplacian_of_differentiableAt_gradient
    have hc := hs.contDiffAt (x := ((x,y),s)) (((h.isOpen.prod h.isOpen).prod isOpen_Ioi).mem_nhds
      ⟨⟨hx,hy⟩,hpos⟩)
    have hcomp := hc.comp x (show ContDiffAt ℝ ∞ (fun z => ((z,y),s)) x by fun_prop)
    have hg : ContDiffAt ℝ ∞ (fun z => domainHeatKernel (𝓡 d) h.rank h.opens h.nonempty
        h.compact z y s) x :=
      hcomp
    exact (hg.gradient_right (m := 1) (by simp)).differentiableAt (by simp)
  intro x hx f hf
  let φ : DomainSmoothCompact (𝓡 d) h.opens :=
    DomainSmoothCompact.mk ⟨f,hf.1.contMDiff⟩ hf.2.1 hf.2.2
  have hφ : ⇑φ = f :=
    DomainSmoothCompact.coe_mk ⟨f,hf.1.contMDiff⟩ hf.2.1 hf.2.2
  have ht := tendsto_integral_domainHeatKernel_mul (𝓡 d) h.rank h.opens h.nonempty h.compact hx φ
  rw [flat_volume,hφ] at ht
  exact ht

theorem fundamental_eq (hp : Fundamental U (heatOn U)) (hd : 1 ≤ d)
    (ho : IsOpen U) (hb : Bornology.IsBounded U) (ht : 0 < t) {f : Euc d → ℝ}
    (hf : ContinuousOn f U) (hi : IntegrableOn f U) (he : (∫ x in U, f x) = Drum.heatTrace U t)
    (hle : ∀ x ∈ U, f x ≤ heatOn U x x t) :
    EqOn (fun x => kernel U t x x) f U := by
  have hk := integrable_diag ho hb.measure_lt_top.ne ht
  have hn : 0 ≤ᵐ[volume.restrict U] (fun x => kernel U t x x - f x) := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    exact sub_nonneg.mpr (hle x hx)
  have hz : (∫ x in U, kernel U t x x - f x) = 0 := by
    rw [integral_sub hk hi,he,← heatTrace_eq_integral hd ho hb.measure_lt_top.ne ht]
    exact sub_self _
  have hae := (integral_eq_zero_iff_of_nonneg_ae hn (hk.sub hi)).mp hz
  refine Measure.eqOn_of_ae_eq (hae.mono fun x hx => sub_eq_zero.mp hx) ?_ hf
    (by rw [ho.interior_eq]; exact subset_closure)
  exact hp.1.continuousOn.comp (f := fun x => ((x,x),t))
    (by fun_prop) (fun x hx => ⟨⟨hx,hx⟩,ht⟩)

theorem bridge_from_bounded (hd : 1 ≤ d) (hb : Brownian d) : BridgeLaw d := by
  intro t ht
  obtain ⟨μ,hμ,h⟩ := hb t ht
  refine ⟨μ,hμ,?_⟩
  intro x A U ho hx
  let S := fun n => stays x A (sectionAt U n)
  have hm : Monotone S := by
    intro n m hnm path hpath u
    exact section_mono U hnm (hpath u)
  have hwhole : (⋃ n, S n) = stays x A U := by
    ext path
    constructor
    · intro hpath
      obtain ⟨n,hn⟩ := mem_iUnion.mp hpath
      exact fun u => (hn u).1
    intro hpath
    have hc : Continuous (fun u => x + A (path u)) := continuous_const.add (A.continuous.comp path.continuous)
    obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_ball 0).mp (isCompact_range hc).isBounded
    obtain ⟨n,hn⟩ := exists_nat_gt r
    exact mem_iUnion.mpr ⟨n,fun u => ⟨hpath u,
      Metric.ball_subset_ball hn.le (hr (mem_range_self u))⟩⟩
  have ha := tendsto_measure_iUnion_atTop (μ := μ) hm
  rw [hwhole] at ha
  constructor
  · rw [← hwhole]
    exact MeasurableSet.iUnion fun n => (h A _ (section_open ho n) (section_bounded U n)).1 x
  have hlim := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp ha
  apply tendsto_nhds_unique (tendsto_kernel ho t x x)
  refine (hlim.const_mul ((4*Real.pi*t)^(-(d:ℝ)/2))).congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (dist x 0)] with n hn
  have hxn : x ∈ sectionAt U n := ⟨hx,hn⟩
  have hr : RegularData (sectionAt U n) := ⟨hd,section_open ho n,section_bounded U n,x,hxn⟩
  obtain ⟨_,hc,hi,he,hq⟩ := h A _ hr.isOpen hr.bounded
  have hp := positive_fundamental hr
  have heq := fundamental_eq hp hd hr.isOpen hr.bounded ht hc hi he (hq _ hp) hxn
  dsimp only at heq
  rw [kernel_of_bounded hr.isOpen hr.bounded] at heq
  exact heq.symm

end DrumShape
