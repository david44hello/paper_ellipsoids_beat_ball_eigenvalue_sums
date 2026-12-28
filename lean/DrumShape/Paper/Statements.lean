-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.Cells
public import DrumShape.Proofs.Brownian
public import DrumShape.Proofs.AxisRank
public import DrumShape.Proofs.BandProof
public import DrumShape.Proofs.Disk
public import DrumShape.Proofs.LocalProof
public import DrumShape.Proofs.LargeDomains
public import DrumShape.Proofs.PersistenceProof

@[expose] public noncomputable section
namespace DrumShape

/-- Theorem 1.1 from classical ball separation, Bessel zero estimates,
the Rellich identities, the Dirichlet spectral theorem and Weyl's law. -/
theorem theorem_1_1 {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    (modes : SeparatedData d) (hz : RootBounds modes.root) (hR : Rellich modes.σ)
    (hF : FormSpectrum d) (hW : WeylEigenvalue d) :
    RankConclusion d := modes.rank hd hz hR hF hW

/-- Theorems 7.1 and 7.2 with the same positive surface constant.
The insertion argument uses the perimeter formula for polytope faces. -/
theorem theorem_7_1_and_7_2 {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hlo : 19/20 ≤ γ) (hhi : γ < 1)
    (hm : MeansBelow d) (hS : EuclideanArea d) (hFL : BallAsymptotic d γ)
    (hu : MeansUpperOne d) (hloss : MeansLowerOne d) (hco : SmoothCoarea d)
    (hBV : BVConcentration d)
    {C : ℝ} (hC : 0 < C) (hi : QuantitativeIso d C)
    (hAL : LiftIdentity d) (hs : SignedCount d) (h2 : ShapesTwoLower d)
    (hB : Brownian d) (hT : MeansTrace d) (hdiff : MeasureDifferentiation d)
    (hV : VagueSelection d) (hP : PerimeterStructure d) (hpoly : PolytopeArea d) :
    ∃ s, Expansion d γ s ∧ Profiles d γ s ∧ CellLimit d γ s := by
  have hp := ballArea_pos (by omega) (hS 0)
  obtain ⟨hc,hX⟩ := coercive_below hd (γ := γ) ⟨hlo,hhi.le⟩ hm
  have hcell := cell_estimates hd hAL hs (hS 0) hu (extract_profiles hd hS hloss hco hBV)
    hC hi h2 (bridge_from_bounded (by omega) hB) hT hdiff hV hP hpoly
  obtain ⟨b,happ,hw⟩ := with_cell_witness hd hAL hs hcell γ _ (by linarith) hc hX
  obtain ⟨s,hex,hprof,ht⟩ := shape_pair_limit (by linarith : 0 < γ) hc hX hp
    (normalized_unit (by omega)) hFL
    (compactness_of_extraction hd hu (extract_profiles hd hS hloss hco hBV) hC hi hp) b happ
  exact ⟨s,hex,hprof,heatOn,_,b,heat_diagonal (by omega),hc,ht,hw⟩

/-- Theorem 12.1 for both classes, with the extension strictly above the unrestricted
threshold in that class. The order control at each positive order uses the lift and the
signed count bound. All inputs below are hypotheses of the joint conclusion. -/
theorem theorem_12_1 {d : ℕ} (hd : 2 ≤ d) (hm : MeansBelow d) (hm' : MeansAbove d)
    (hl : LeadingBall d) (hsigned : SignedCount d) (hAL : LiftIdentity d)
    (hS : EuclideanArea d) (hFL : ∀ γ, 0 < γ → BallAsymptotic d γ)
    (hu' : MeansUpperOne d) (hloss : MeansLowerOne d) (hco : SmoothCoarea d)
    (hBV : BVConcentration d)
    {C : ℝ} (hC : 0 < C) (hi : QuantitativeIso d C)
    (h2 : ShapesTwoLower d) (hB : Brownian d) (hT : MeansTrace d) (hdiff : MeasureDifferentiation d)
    (hV : VagueSelection d) (hP : PerimeterStructure d) (hpoly : PolytopeArea d) :
    CriticalConclusion d := by
  have hp := ballArea_pos (by omega) (hS 0)
  have hcell := cell_estimates hd hAL hsigned (hS 0) hu' (extract_profiles hd hS hloss hco hBV)
    hC hi h2 (bridge_from_bounded (by omega) hB) hT hdiff hV hP hpoly
  exact critical_of_compactness hd hm hm' (large_domains hd hl) (order_control hd hAL hsigned) hAL hp hFL
    (compactness_of_extraction hd hu' (extract_profiles hd hS hloss hco hBV) hC hi hp)
    (approximants_of_cells hd hAL hsigned hcell)

/-- Theorem 12.2 under the leading ball law, cube differentiation, spectral
projections, IMS, layer integration, order lift, cube tiling and the count estimate of
Means. Both estimates use R ≥ 8 and volume R^d. The limiting statements are for
subcritical near-optimizers. -/
theorem theorem_12_2 {d : ℕ} (hd : 2 ≤ d) {σ a : ℝ} (hs : 0 ≤ σ) (ha : 0 < a)
    (hl : LeadingBall d) (hDiff : CubeDifferentiation d)
    (hp : SpectralProjection d) (hI : IMS d) (hL : SpectralLayers d)
    (hAL : LiftIdentity d) (hc : CubePolya d) (hsh : ShiftCount d) :
    SpreadConclusion d σ a ∧ AllCubes d σ a := by
  have hC := fun family => large_domains hd hl family σ hs
  exact ⟨spread_from_bounds hd hs ha hC hDiff (local_proof hd hs hC hp hI hL hAL hc hsh),
    all_cubes hd hs ha (hC _) hp hI hL hAL hc⟩

/-- Theorem 13.1. For all sufficiently large real cutoffs, the selected blocks have
strict discrete comparison at nonnegative orders and the deficit estimate through order
one on the indicated closed energy intervals, given sphere area, the record and
high-order bounds and the order-two asymptotic. -/
theorem theorem_13_1 {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (he : ε ∈ Set.Ioo (0:ℝ) (1/2))
    (hS : SphereArea d) (hm : RecordBounds d)
    (h71 : ∀ U : Set (Drum.Euc d), Drum.IsFiniteVolOpen U → MeansHighOrderDiscreteBound U)
    (h : ShapesTwo d) :
    BlocksConclusion d ε := by
  have hA := area_scaling (by omega) hS
  have hp := ballArea_pos (by omega) hS
  exact blocks_from_average hd he hA hp hm (persistence_of_recordBounds hd hA hp hm h71)
    (average_at_one hd hp hA h)

/-- Corollary 13.2. Under the hypotheses below the proportion and the rank shift use
the same dimensional constant. The count input is the lower side of the two-term law.
-/
theorem corollary_13_2 {d : ℕ} (hd : 2 ≤ d) (hS : EuclideanArea d) (hm : RecordBounds d)
    (h71 : ∀ U : Set (Drum.Euc d), Drum.IsFiniteVolOpen U → MeansHighOrderDiscreteBound U)
    (hcount : UnitBallCounting d) (hu : MeansUpperOne d)
    (hu' : MeansAbove d) (hloss : MeansLowerOne d) (hco : SmoothCoarea d)
    (hBV : BVConcentration d) {C : ℝ} (hC : 0 < C)
    (hi : QuantitativeIso d C) (h2 : ShapesTwoLower d) :
    StableConclusion d := by
  have hA := area_scaling (by omega) (hS 0)
  have hp := ballArea_pos (by omega) (hS 0)
  exact stable_with_inputs hd hA hp hm (persistence_of_recordBounds hd hA hp hm h71)
    (ball_count_bound hA hcount) (enhanced_average hd (hS 0) hu hu'
      (extract_profiles hd hS hloss hco hBV) hC hi h2)

end DrumShape
