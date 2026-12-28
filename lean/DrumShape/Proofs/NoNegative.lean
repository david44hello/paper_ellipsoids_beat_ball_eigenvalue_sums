-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

theorem no_negative {g : ℝ} {P p f : ℝ → ℝ}
    (hf : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < f r)
    (hp : Tendsto (fun r => p r / f r) (𝓝[>] 0) (𝓝 0))
    (hP : Tendsto (fun r => P r / f r) (𝓝[>] 0) (𝓝 g))
    (hfreq : ∀ u ∈ Ioo (0:ℝ) 1, ∀ q ∈ Ioo (0:ℝ) (u^d),
      ∃ᶠ r in 𝓝[>] (0:ℝ), q * f r ≤ f (u*r))
    (hc : ∀ u ∈ Ioo (0:ℝ) 1, ∃ K : ℝ, ∀ r : ℝ, 0 < r →
      f (u*r) ≤ P r + K * p r) : 1 ≤ g := by
  have hq_bound : ∀ u ∈ Ioo (0 : ℝ) 1,
      ∀ q ∈ Ioo (0 : ℝ) (u ^ d), q ≤ g := by
    intro u hu q hq
    obtain ⟨K, hK⟩ := hc u hu
    have hconst : Tendsto (fun _ : ℝ => K) (𝓝[>] (0 : ℝ)) (𝓝 K) :=
      tendsto_const_nhds
    have hlim : Tendsto (fun r => P r / f r + K * (p r / f r))
        (𝓝[>] (0 : ℝ)) (𝓝 g) := by
      simpa only [mul_zero, add_zero] using hP.add (hconst.mul hp)
    by_contra hqg
    have hgq : g < q := lt_of_not_ge hqg
    have hlt : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        P r / f r + K * (p r / f r) < q :=
      hlim.eventually (isOpen_Iio.mem_nhds hgq)
    have hrpos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r :=
      self_mem_nhdsWithin
    have hnot : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        ¬ q * f r ≤ f (u * r) := by
      filter_upwards [hf, hrpos, hlt] with r hfr hr hltr
      intro hsmall
      have hbound : q * f r ≤ P r + K * p r :=
        hsmall.trans (hK r hr)
      have hdiv : q ≤ P r / f r + K * (p r / f r) := by
        calc
          q ≤ (P r + K * p r) / f r := (le_div_iff₀ hfr).2 hbound
          _ = P r / f r + K * (p r / f r) := by ring
      exact (not_le_of_gt hltr) hdiv
    exact (hfreq u hu q hq) hnot
  have hpow_bound : ∀ u ∈ Ioo (0 : ℝ) 1, u ^ d ≤ g := by
    intro u hu
    by_contra h
    have hgu : g < u ^ d := lt_of_not_ge h
    have hpow_pos : (0 : ℝ) < u ^ d := pow_pos hu.1 d
    have hm : max g 0 < u ^ d := max_lt_iff.mpr ⟨hgu, hpow_pos⟩
    obtain ⟨q, hqlo, hqhi⟩ := exists_between hm
    have hqpos : 0 < q := lt_of_le_of_lt (le_max_right g 0) hqlo
    have hgq : g < q := lt_of_le_of_lt (le_max_left g 0) hqlo
    exact (not_lt_of_ge (hq_bound u hu q ⟨hqpos, hqhi⟩)) hgq
  have hlim : Tendsto (fun u : ℝ => u ^ d)
      (𝓝[<] (1 : ℝ)) (𝓝 ((1 : ℝ) ^ d)) :=
    (((continuous_id : Continuous (fun u : ℝ => u)).pow d).tendsto 1).mono_left
      nhdsWithin_le_nhds
  have hpos : ∀ᶠ u : ℝ in 𝓝[<] (1 : ℝ), 0 < u :=
    mem_nhdsWithin_of_mem_nhds
      (isOpen_Ioi.mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))
  have hlt : ∀ᶠ u : ℝ in 𝓝[<] (1 : ℝ), u < 1 :=
    self_mem_nhdsWithin
  have hfinal : (1 : ℝ) ^ d ≤ g := by
    apply le_of_tendsto hlim
    filter_upwards [hpos, hlt] with u hu0 hu1
    exact hpow_bound u ⟨hu0, hu1⟩
  simpa only [one_pow] using hfinal

end DrumShape
