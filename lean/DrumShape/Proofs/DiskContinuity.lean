-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.DiskGap
public import DrumShape.Proofs.Polar

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Real

theorem roundDisk_member (x : Euc 2) {r : ℝ} (hr : 0 < r) :
    x ∈ roundDisk r 0 ↔ ‖x‖ < r := by
  change r⁻¹ • (x - 0) ∈ Metric.ball (0:Euc 2) 1 ↔ _
  rw [sub_zero,Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr), inv_mul_lt_iff₀ hr,mul_one]

theorem polar_point (x : Euc 2) :
    ∃ θ : ℝ, x 0 = ‖x‖ * cos θ ∧ x 1 = ‖x‖ * sin θ := by
  let z : ℂ := ⟨x 0,x 1⟩
  have he : ‖x‖ = ‖z‖ := by
    have h : ‖x‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Complex.sq_norm,Complex.normSq_apply]
      simp [z,Real.norm_eq_abs,pow_two]
    nlinarith [norm_nonneg x,norm_nonneg z]
  exact ⟨z.arg,by rw [he,Complex.norm_mul_cos_arg],by rw [he,Complex.norm_mul_sin_arg]⟩

theorem polar_norm {x : Euc 2} {r θ : ℝ} (hr : 0 ≤ r)
    (hx : x 0 = r*cos θ) (hy : x 1 = r*sin θ) : ‖x‖ = r := by
  have h : ‖x‖ ^ 2 = r^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp only [Real.norm_eq_abs,sq_abs,hx,hy,mul_pow]
    nlinarith only [congrArg (fun a => r^2*a) (sin_sq_add_cos_sq θ)]
  nlinarith [norm_nonneg x]

def innerRadius (t : ℝ) := (1-|t|) / sqrt (1+t^2/2)
def outerRadius (t : ℝ) := (1+|t|) / sqrt (1+t^2/2)

theorem disk_inclusion {t : ℝ} (ht : |t| < 1) :
    roundDisk (innerRadius t) 0 ⊆ disk t ∧ disk t ⊆ roundDisk (outerRadius t) 0 := by
  have hp := sqrt_pos.mpr (normalizer_pos t)
  have h1 : 0 < innerRadius t := div_pos (sub_pos.mpr ht) hp
  have h2 : 0 < outerRadius t := div_pos (by positivity) hp
  have hcos (θ : ℝ) : |t*cos (3*θ)| ≤ |t| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  constructor
  · intro x hx
    obtain ⟨θ,hx0,hx1⟩ := polar_point x
    refine ⟨θ,‖x‖,norm_nonneg _,((roundDisk_member x h1).mp hx).trans_le ?_,hx0,hx1⟩
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hcos θ)).1]) hp.le
  · rintro x ⟨θ,r,hr,hl,hx,hy⟩
    rw [roundDisk_member x h2,polar_norm hr hx hy]
    exact hl.trans_le (div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hcos θ)).2]) hp.le)

theorem disk_open {t : ℝ} (ht : |t| < 1) : IsOpen (disk t) := by
  let f := fun x : Euc 2 => ‖x‖ * sqrt (1+t^2/2)
  let g := fun x : Euc 2 => 1 + t * (4*(x 0 / ‖x‖)^3 - 3*(x 0 / ‖x‖))
  have hp := sqrt_pos.mpr (normalizer_pos t)
  have hiff (x : Euc 2) (hne : x ≠ 0) : x ∈ disk t ↔ f x < g x := by
    have hpos := norm_pos_iff.mpr hne
    have hcos (θ : ℝ) (hθ : x 0 = ‖x‖ * cos θ) : g x = 1+t*cos (3*θ) := by
      unfold g
      rw [hθ,mul_div_cancel_left₀ _ hpos.ne',Real.cos_three_mul]
    constructor
    · rintro ⟨θ,r,hr,hs,hx,hy⟩
      have he := polar_norm hr hx hy
      rw [hcos θ (he.symm ▸ hx : x 0 = ‖x‖ * cos θ)]
      unfold f
      rw [he]
      exact (lt_div_iff₀ hp).mp hs
    · intro hl
      obtain ⟨θ,hx,hy⟩ := polar_point x
      rw [hcos θ hx] at hl
      exact ⟨θ,‖x‖,hpos.le,(lt_div_iff₀ hp).mpr hl,hx,hy⟩
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  by_cases hn : x = 0
  · subst x
    have hpos : 0 < innerRadius t := div_pos (sub_pos.mpr ht) hp
    exact Filter.mem_of_superset ((roundDisk_open (innerRadius t) 0).mem_nhds
      ((roundDisk_member 0 hpos).mpr (by simpa using hpos))) (disk_inclusion ht).1
  have hf : ContinuousAt f x := by unfold f; fun_prop
  have hg : ContinuousAt g x := by unfold g; fun_prop (disch := exact norm_ne_zero_iff.mpr hn)
  filter_upwards [eventually_ne_nhds hn,hf.eventually_lt hg ((hiff x hn).mp hx)] with z hz hlt
  exact (hiff z hz).mpr hlt

theorem disk_spectral_continuity (k : ℕ) :
    Tendsto (fun t => dirichletEig (disk t) k) (𝓝 0) (𝓝 (dirichletEig (ball 2) k)) := by
  have ha : Tendsto innerRadius (𝓝 0) (𝓝 1) := by
    have h : ContinuousAt innerRadius 0 := by unfold innerRadius; fun_prop (disch := norm_num)
    simpa [innerRadius] using h.tendsto
  have hb : Tendsto outerRadius (𝓝 0) (𝓝 1) := by
    have h : ContinuousAt outerRadius 0 := by unfold outerRadius; fun_prop (disch := norm_num)
    simpa [outerRadius] using h.tendsto
  have hc {r : ℝ → ℝ} (hr : Tendsto r (𝓝 0) (𝓝 1)) :
      Tendsto (fun t => dirichletEig (roundDisk (r t) 0) k) (𝓝 0) (𝓝 (dirichletEig (ball 2) k)) := by
    have h := (hr.zpow₀ (-2) (Or.inl one_ne_zero)).mul_const (dirichletEig (ball 2) k)
    rw [one_zpow,one_mul] at h
    exact h.congr' ((hr.eventually (lt_mem_nhds zero_lt_one)).mono
      (fun t ht => (roundDisk_eigen ht 0 k).symm))
  have hs : ∀ᶠ t : ℝ in 𝓝 0, |t| < 1 := by
    simpa using (show ContinuousAt (fun t : ℝ => |t|) 0 by fun_prop).eventually
      (gt_mem_nhds (show |(0:ℝ)| < 1 by norm_num))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hc hb) (hc ha)
  · filter_upwards [hs] with t ht
    exact dirichletEig0_anti_domain (by decide) (disk_open ht)
      ((roundDisk_ne _ _).mono (disk_inclusion ht).1) (disk_inclusion ht).2 _
  · filter_upwards [hs] with t ht
    exact dirichletEig0_anti_domain (by decide) (roundDisk_open _ _) (roundDisk_ne _ _)
      (disk_inclusion ht).1 _

end DrumShape
