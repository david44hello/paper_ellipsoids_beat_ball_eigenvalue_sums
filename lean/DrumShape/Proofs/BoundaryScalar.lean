-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

theorem boundary_limit (hd : 2 ≤ d) {h g b : ℝ} (hh : 0 < h)
    {P N M error : ℝ → ℝ} {D : ℝ}
    (hp : Tendsto (fun r => P r / (2*r)^(d-1)) (𝓝[>] 0) (𝓝 (g/h)))
    (hn : Tendsto (fun r => N r / (2*r)^(d-1)) (𝓝[>] 0) (𝓝 (1/h-b)))
    (hm : Tendsto (fun r => M r / r^d) (𝓝[>] 0) (𝓝 0))
    (he : Tendsto error atTop (𝓝 0))
    (hc : ∀ u ∈ Ioo (0:ℝ) 1, ∀ w : ℝ, 1 ≤ w → ∀ r : ℝ, 0 < r →
      b * (2*(u*r))^(d-1) - error w * (2*r)^(d-1) -
        D*w/((1-u)*r) * M r ≤ P r - N (u*r)) :
    1 ≤ g := by
  have hd' : d = (d - 1) + 1 := by omega
  have hrpos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r :=
    self_mem_nhdsWithin
  have hid0 : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hbound :
      ∀ u ∈ Ioo (0 : ℝ) 1, ∀ w : ℝ, 1 ≤ w →
        u ^ (d - 1) * (1 / h) - error w ≤ g / h := by
    intro u hu w hw
    have hu0 : u ≠ 0 := ne_of_gt hu.1
    have hu1 : 1 - u ≠ 0 := ne_of_gt (sub_pos.mpr hu.2)
    have hscale :
        Tendsto (fun r : ℝ => u * r) (𝓝[>] 0) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa only [mul_zero] using hid0.const_mul u
      · filter_upwards [hrpos] with r hr
        exact mul_pos hu.1 hr
    have hn_comp :
        Tendsto (fun r : ℝ => N (u * r) / (2 * (u * r)) ^ (d - 1))
          (𝓝[>] 0) (𝓝 (1 / h - b)) :=
      hn.comp hscale
    have hn_scaled :
        Tendsto (fun r : ℝ => N (u * r) / (2 * r) ^ (d - 1))
          (𝓝[>] 0) (𝓝 (u ^ (d - 1) * (1 / h - b))) := by
      have hn_mul := hn_comp.const_mul (u ^ (d - 1))
      have hEq :
          (fun r : ℝ =>
            u ^ (d - 1) * (N (u * r) / (2 * (u * r)) ^ (d - 1))) =ᶠ[𝓝[>] 0]
          (fun r : ℝ => N (u * r) / (2 * r) ^ (d - 1)) := by
        filter_upwards [hrpos] with r hr
        have hupow : u ^ (d - 1) ≠ 0 := pow_ne_zero _ hu0
        have hspow : (2 * r) ^ (d - 1) ≠ 0 :=
          ne_of_gt (pow_pos (mul_pos (by norm_num) hr) _)
        rw [show 2 * (u * r) = u * (2 * r) by ring, mul_pow]
        field_simp [hu0, hr.ne', hupow, hspow]
      exact (tendsto_congr' hEq).mp hn_mul
    let c : ℝ := D * w / ((1 - u) * 2 ^ (d - 1))
    have hleft :
        Tendsto
          (fun r : ℝ =>
            b * u ^ (d - 1) - error w - c * (M r / r ^ d))
          (𝓝[>] 0) (𝓝 (b * u ^ (d - 1) - error w)) := by
      have ht :=
        (tendsto_const_nhds :
          Tendsto (fun _ : ℝ => b * u ^ (d - 1) - error w)
            (𝓝[>] 0) (𝓝 (b * u ^ (d - 1) - error w))).sub
          (hm.const_mul c)
      simpa only [mul_zero, sub_zero] using ht
    have hnormal :
        ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
          b * u ^ (d - 1) - error w - c * (M r / r ^ d) ≤
            P r / (2 * r) ^ (d - 1) -
              N (u * r) / (2 * r) ^ (d - 1) := by
      filter_upwards [hrpos] with r hr
      have hr0 : r ≠ 0 := ne_of_gt hr
      have hrn : r ^ (d - 1) ≠ 0 := pow_ne_zero _ hr0
      have h2n : (2 : ℝ) ^ (d - 1) ≠ 0 :=
        pow_ne_zero _ (by norm_num)
      have hs : 0 < (2 * r) ^ (d - 1) :=
        pow_pos (mul_pos (by norm_num) hr) _
      have hs0 : (2 * r) ^ (d - 1) ≠ 0 := ne_of_gt hs
      have hpow : r ^ d = r ^ (d - 1) * r := by
        calc
          r ^ d = r ^ ((d - 1) + 1) :=
            congrArg (fun k : ℕ => r ^ k) hd'
          _ = r ^ (d - 1) * r := pow_succ r (d - 1)
      have hsurface :
          b * (2 * (u * r)) ^ (d - 1) / (2 * r) ^ (d - 1) =
            b * u ^ (d - 1) := by
        rw [show 2 * (u * r) = u * (2 * r) by ring, mul_pow]
        field_simp [hs0]
      have herror :
          error w * (2 * r) ^ (d - 1) / (2 * r) ^ (d - 1) =
            error w := by
        field_simp [hs0]
      have hcorrection :
          (D * w / ((1 - u) * r) * M r) / (2 * r) ^ (d - 1) =
            c * (M r / r ^ d) := by
        dsimp only [c]
        rw [mul_pow, hpow]
        field_simp [hu1, hr0, hrn, h2n]
      have hdiv := (div_le_div_iff_of_pos_right hs).2 (hc u hu w hw r hr)
      simpa only [sub_div, hsurface, herror, hcorrection] using hdiv
    have hlimit :
        b * u ^ (d - 1) - error w ≤
          g / h - u ^ (d - 1) * (1 / h - b) :=
      le_of_tendsto_of_tendsto hleft (hp.sub hn_scaled) hnormal
    nlinarith only [hlimit]
  have hu_bound :
      ∀ u ∈ Ioo (0 : ℝ) 1, u ^ (d - 1) * (1 / h) ≤ g / h := by
    intro u hu
    have hleft :
        Tendsto (fun w : ℝ => u ^ (d - 1) * (1 / h) - error w)
          atTop (𝓝 (u ^ (d - 1) * (1 / h))) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds :
          Tendsto (fun _ : ℝ => u ^ (d - 1) * (1 / h))
            atTop (𝓝 (u ^ (d - 1) * (1 / h)))).sub he
    apply le_of_tendsto_of_tendsto hleft tendsto_const_nhds
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with w hw
    exact hbound u hu w hw
  have hid1 :
      Tendsto (fun u : ℝ => u) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlast :
      Tendsto (fun u : ℝ => u ^ (d - 1) * (1 / h))
        (𝓝[<] (1 : ℝ)) (𝓝 (1 / h)) := by
    simpa only [one_pow, one_mul] using
      (hid1.pow (d - 1)).mul_const (1 / h)
  have hpos : ∀ᶠ u : ℝ in 𝓝[<] (1 : ℝ), 0 < u :=
    (show ∀ᶠ u : ℝ in 𝓝 (1 : ℝ), 0 < u from
      Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono
        nhdsWithin_le_nhds
  have hupper : ∀ᶠ u : ℝ in 𝓝[<] (1 : ℝ), u < 1 :=
    self_mem_nhdsWithin
  have hfinal : 1 / h ≤ g / h := by
    apply le_of_tendsto_of_tendsto hlast tendsto_const_nhds
    filter_upwards [hpos, hupper] with u hu0 hu1
    exact hu_bound u ⟨hu0, hu1⟩
  exact (div_le_div_iff_of_pos_right hh).mp hfinal

end DrumShape
