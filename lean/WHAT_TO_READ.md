# Reading the Dirichlet proofs

Dave Goel · Version 2

Start with [the comparison statements](RegistryChallenge.lean). This file uses only Mathlib imports. The definitions specify the analytic hypotheses as well as the conclusions. Each open body in this file marks a comparison target. [The solution](RegistrySolution.lean) imports [the proof library](DrumShape.lean). It has the same eight theorem names for nine numbered results because Theorems 7.1 and 7.2 share one coefficient.

The comments above the compared theorems summarize the hypotheses. Each declaration gives the complete list. All other comments in the library, including file introductions, are short descriptions. They do not always repeat each hypothesis. The Lean statement below the comment specifies exactly what is proved.

## Definitions and conventions

The definitions used by the comparison are collected in [the library definitions](Drum/Defs/Core.lean). The dimension is a natural number. In positive dimension on nonempty open sets the Dirichlet eigenvalues are infima of quadratic-form upper bounds on real smooth compactly supported subspaces. The zero-based index in `dirichletEig0` is one below the positive rank in `dirichletEig`. For open sets of finite volume at positive heat time and positive Riesz order the sums converge and include multiplicities. At order zero `riesz` uses the closed count, including the cutoff. The radius-one ball in the deformation results and the volume-one ball in the shape results play different roles.

The standard outside results are explicit hypotheses. The kernel dependency list alone does not record them. Read the [rank and energy inputs](RANK_SOURCES.md), [shape and profile inputs](PROFILE_SOURCES.md), and [disk, heat and localization inputs](ANALYTIC_INPUTS.md) alongside the declarations. The [claim map](CLAIM_MAP.tsv) also lists supporting arguments and omissions.

The classical linearization of the flow velocity at a sphere is also argued in the paper. The two variation inputs use the published formulas identified in the source notes. The empty flow has no boundary and the average curvature is set to zero there. For sufficiently small deformations the disk flows have area pi on the whole stated interval [0,T]. For nonnegative time on open sets of finite volume the variational loss uses an infimum over the smooth compact core, which is dense in the Dirichlet form norm. The cost on that core is continuous in the form norm.

The heat kernel construction uses the imported manifold library. Mathlib supplies the measure and integration theory, Hilbert space results, real analysis and asymptotics used throughout the proof. The finite sign checks use rational arithmetic in Lean.

For an example, [the unit ball](DrumShape/Proofs/Examples.lean) belongs to both classes. In dimension at least two `witness` proves positivity of its variational loss at time one, divergence of the eigenvalues and a nonzero count for all sufficiently large energies. The theorem concerns the domain and these quantities. The outside hypotheses of the comparison remain explicit assumptions.

## Routes through the proof

- For Theorem 1.1, [AxisRank](DrumShape/Proofs/AxisRank.lean) passes from separated ball modes to the sums of directional moments. [FormBasis](DrumShape/Proofs/FormBasis.lean) gives the expansion of transported trials. [Rank](DrumShape/Proofs/Rank.lean) combines the occupation and exceptional-rank arguments.
- For Theorem 1.2, [BandProof](DrumShape/Proofs/BandProof.lean) makes the final parameter choices. [BandCover](DrumShape/Proofs/BandCover.lean) selects intervals. [InsertTrace](DrumShape/Proofs/InsertTrace.lean) inserts modes. [ReturnTrace](DrumShape/Proofs/ReturnTrace.lean) compares occupied modes at the endpoint to the original ball. [EllipsoidSpeed](DrumShape/Proofs/EllipsoidSpeed.lean) controls the shape derivative.
- For Theorem 6.1, start with [Disk](DrumShape/Proofs/Disk.lean). [DiskCount](DrumShape/Proofs/DiskCount.lean) locates the gap. [DiskShift](DrumShape/Proofs/DiskShift.lean) sums the second variations given Berger's branch formulas. [DiskBounds](DrumShape/Proofs/DiskBounds.lean) and [DiskVariation](DrumShape/Proofs/DiskVariation.lean) give the exact rational estimates and weighted signs. [DiskSpeed](DrumShape/Proofs/DiskSpeed.lean) proves the flow estimate. [DiskGap](DrumShape/Proofs/DiskGap.lean) proves gap persistence using the geometry lemmas. The two supplementary examples in Propositions 5.1 and 5.2 are outside this formalization. For the Section 6 remark, [DiskCertificate](DrumShape/Proofs/DiskCertificate.lean) proves divergence of the series over eigenvalues strictly above any cutoff greater than the first eigenvalue, given normalized ball modes, the Rellich identity, a constant ground-state normal derivative and a separated subsequence for a normalized angular factor. The Poincaré estimate implies positivity of the first eigenvalue, hence the constant is nonzero. Squaring the separated normal derivative in the Rellich identity gives twice the eigenvalue as the squared coefficient. Substitution into the boundary integral gives the diverging series. Other claims of the remark are outside the formalization.
- For Theorems 7.1 and 7.2, [Cells](DrumShape/Proofs/Cells.lean) combines approximation, a local lower bound and recovery. `with_cell_witness` in Cells supplies the corrected infima, [Shape](DrumShape/Proofs/Shape.lean) proves their convergence and [CellLimit](DrumShape/Proofs/CellLimit.lean) supplies the heat diagonal. [The main declaration](DrumShape/Paper/Statements.lean) combines them. Equality of this auxiliary formula with the successive limits in Section 9 is outside the claim. The actual lower and upper estimates use the same coefficient.
- For Theorem 12.1, [Threshold](DrumShape/Proofs/Threshold.lean) treats the two classes and applies the shape theorem only in the unrestricted one. For Theorem 12.2, [LocalProof](DrumShape/Proofs/LocalProof.lean) and [Localization](DrumShape/Proofs/Localization.lean) treat the cube and stack estimates, then give both consequences for subcritical sequences. The unrestricted class consists of open sets of positive finite volume. Stacks are bounded members of this class with convex sections at almost every height along the first axis. The unnumbered equivalence following Theorem 12.2 is outside the formalization. No existence of a positive subcritical order is asserted.
- For Theorem 13.1 and Corollary 13.2, read [the terminal deductions](DrumShape/Paper/Statements.lean) with [Records](DrumShape/Proofs/Records.lean) and [PersistenceProof](DrumShape/Proofs/PersistenceProof.lean). Theorem 13.1 assumes the order-two supremum asymptotic. Corollary 13.2 assumes an order-two profile lower bound and uses the high-order discrete comparison, as well as sphere area, the record, loss and count estimates, coarea, concentration and quantitative isoperimetry. The conclusions refer to selected blocks of consecutive integer ranks. They do not assert an improvement at every rank.

## What each check establishes

The build checks Lean proof terms. [The axiom probe](PrintAxioms.lean) lists the eight terminal statements and the kernel axioms used by those declarations. The source scan permits open proof slots only in the independent comparison file. The audit covers the declarations named by the claim map. Comparator compares the library with the formal targets. An independent kernel such as nanoda can check the exported proof terms separately. Correspondence of the formal targets with the paper requires reading both texts.

See [the source notices](THIRD_PARTY.md) for the heat-kernel and approximation sources and applicable licenses.

## Ranges of the operations

The [spectrum estimates](Drum/Proofs/Spectrum.lean) include nonemptiness and lower boundedness of the trial bounds and divergence of the eigenvalues on nonempty finite-volume open sets in positive dimension. The finite cutoff for each positive order is in [Endpoint](DrumShape/Proofs/Endpoint.lean). At positive times [FiniteVolume](HeatDomain/FiniteVolume.lean) gives the heat series and its integral. On empty domains both sums and the count are defined as zero. The correction to a cube cost is integrable even for an unbounded open competitor because the cube has finite volume and the normalized diagonal is bounded. See `density_range` in [Heat](DrumShape/Proofs/Heat.lean) and `integrable_j_on` in [SignedHeat](DrumShape/Proofs/SignedHeat.lean).

For nonnegative orders the [ratio estimate](DrumShape/Proofs/Ratio.lean) bounds the supremum for each class. The ball belongs to both. The [threshold proof](DrumShape/Proofs/Threshold.lean) gives nonemptiness and a lower bound for the set defining each critical order under the inputs of Theorem 12.1. In Theorem 12.2 the limiting assertions are implications at orders strictly below the threshold. The geometric formulas for curvature concern smooth compact boundaries, where the signed distance is smooth in a neighborhood of the boundary. The energy derivative in Theorem 1.2 is instantaneous. The statement makes no assertion about existence of a flow on a positive time interval.

The source notes identify the hypotheses that are also argued in the text. See [the spectral resolution](RANK_SOURCES.md#spectral-resolution-and-regularity), [measure differentiation and coarea](PROFILE_SOURCES.md#locations-and-specializations) and [the geometric and spectral input formulas](ANALYTIC_INPUTS.md#additional-source-locations-and-conventions). The Bessel spacing, cluster expansion and velocity linearizations are classical inputs. Lean derives the third-harmonic coefficients, their signs and the resulting inequalities. The cross-reference to another paper's comparison claims is a mathematical interpretation of these inequalities.

## Reproducing the checks

The project uses Lean 4.37.1. The first command in the [overview](README.md#how-to-verify) checks the pinned inputs, builds the library and queries the dependencies of every mapped declaration. The independent comparison is run with `lake comparator`. The input file `comparator.json` names eight targets and permits only Lean’s standard three axioms. The comparison goals use Mathlib imports alone.

Two versions of nanoda checked the exported solution for the comparison targets, the bundled 0.4.31 and standalone 0.4.32. These are two runs of one implementation. To repeat the bundled check, run the following in this folder after putting the toolchain binaries on the command path. It requires `jq`.

```sh
config="$(mktemp)"
jq '.external_kernels = {"nanoda": ["nanoda_bin"]}' comparator.json > "$config" &&
  lake comparator --config="$config"
```

For the standalone version substitute the absolute path of its executable for `nanoda_bin` in the temporary configuration. Neither run substitutes for a mathematical reading of the stated hypotheses.
