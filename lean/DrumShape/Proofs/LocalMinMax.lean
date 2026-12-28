-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.LargeDomains

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open scoped ENNReal NNReal

theorem test_positive {U : Set (Euc d)} {f : Euc d → ℝ}
    (hf : f ∈ testFunctions U) (hne : f ≠ 0) : 0 < mass f := by
  have hc : Continuous (fun x => f x ^ 2) := hf.1.continuous.pow 2
  have hi : Integrable (fun x => f x ^ 2) := hc.integrable_of_hasCompactSupport (hf.2.1.comp_left (g := fun x : ℝ => x^2) (by simp))
  unfold mass
  rw [integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) hi]
  have hs : (Function.support f).Nonempty := Function.support_nonempty_iff.mpr hne
  have ho := hf.1.continuous.isOpen_support
  refine (ho.measure_pos volume hs).trans_le (measure_mono ?_)
  exact fun x hx => pow_ne_zero _ hx

theorem cut_count (hd : 1 ≤ d) (hp : SpectralProjection d) (hI : IMS d)
    {U V W : Set (Euc d)} (hu : IsFiniteVolOpen U) (hv : IsOpen V) (hw : IsOpen W)
    {χ ψ : Euc d → ℝ} {K : ℝ≥0} (hχ : LipschitzWith K χ) (hψ : LipschitzWith K ψ)
    (hχv : tsupport χ ⊆ V) (hψw : tsupport ψ ⊆ W)
    (hpart : ∀ x, (χ x)^2 + (ψ x)^2 = 1)
    {E T : ℝ} (he : 0 < E) (ht : E + 2*(K:ℝ)^2 < T) :
    dirichletCount U E ≤ dirichletCount (U ∩ V) T + dirichletCount (U ∩ W) T := by
  let n := dirichletCount (U ∩ V) T
  let m := dirichletCount (U ∩ W) T
  by_contra! hfail
  have hn : n+m+1 ≤ dirichletCount U E := hfail
  have hle := (le_dirichletCount_iff_eig_le hd hu (by omega : 1 ≤ n+m+1)).mp hn
  have heig : dirichletEig0 U (n+m) < T-2*(K:ℝ)^2 := by
    simpa only [dirichletEig,Nat.add_sub_cancel] using hle.trans_lt (show E < _ by linarith)
  have hne : U.Nonempty := by
    by_contra h
    exact (ne_of_gt hu.2.1) (by rw [not_nonempty_iff_eq_empty.mp h,measure_empty])
  obtain ⟨b,⟨S,hS,hrank,hform⟩,hb⟩ :=
    exists_lt_of_csInf_lt (eigSet_nonempty hd hu.1 hne (n+m)) heig
  have hT : 0 < T := by nlinarith
  have hfin (X : Set (Euc d)) : volume (U ∩ X) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_left hu.2.2.ne
  obtain ⟨p,hp'⟩ := hp _ (hu.1.inter hv) (hfin V) T hT χ K hχ
  obtain ⟨q,hq⟩ := hp _ (hu.1.inter hw) (hfin W) T hT ψ K hψ
  let M : S →ₗ[ℝ] ((Fin n → ℝ) × (Fin m → ℝ)) := (p.prod q).comp S.subtype
  have hker : ¬ Function.Injective M := by
    intro h
    have hcard := LinearMap.finrank_le_finrank_of_injective h
    rw [hrank,Module.finrank_prod] at hcard
    simp at hcard
  have hk := mt LinearMap.ker_eq_bot.mp hker
  obtain ⟨u,hu',hne'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hzero : (p u.val,q u.val) = (0,0) := LinearMap.mem_ker.mp hu'
  have hf := hS u.property
  have hfull : u.val ∈ testFunctions univ := ⟨hf.1,hf.2.1,subset_univ _⟩
  have hs (g : Euc d → ℝ) (X : Set (Euc d)) (hg : tsupport g ⊆ X) :
      tsupport (g*u.val) ⊆ U ∩ X :=
    subset_inter (tsupport_mul_subset_right.trans hf.2.2) (tsupport_mul_subset_left.trans hg)
  have h1 := hp' u.val hfull (hs χ V hχv) (congrArg Prod.fst hzero)
  have h2 := hq u.val hfull (hs ψ W hψw) (congrArg Prod.snd hzero)
  obtain ⟨hm,hi⟩ := hI χ ψ K hχ hψ hpart u.val hfull
  have hpos := test_positive hf (fun h => hne' (Subtype.ext h))
  linarith only [h1,h2,hi,hform _ u.property,congrArg (T*·) hm,
    mul_lt_mul_of_pos_right hb hpos]

end DrumShape
