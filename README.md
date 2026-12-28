# Drums with the Best Tone Averages Become Round, yet in 3D and Higher Ellipsoids Beat the Ball at Almost Every Eigenvalue Sum

Dave Goel · version 2

[The paper](https://doi.org/10.5281/zenodo.25666509) gives the statements. Eight Lean declarations cover nine main results. Theorems 7.1 and 7.2 share a proof. All nine results are proved given explicit hypotheses. The external inputs are not proved here. They include spectral resolution and shape derivatives for the deformations, Berger’s disk perturbation formulas, Riesz and heat estimates for the profile argument, and geometric measure theory for the limiting domains. The [Lean overview](lean/README.md) identifies the inputs to each result, the checks and the scope of the supporting estimates.

## What is in this repository

The [Lean folder](lean/) contains the proofs, statements and verification instructions. The [claim map](lean/CLAIM_MAP.tsv) gives the declaration names. The [third-party folder](third_party/) contains the license texts for reused sources.

Copyright (C) Dave Goel 2026–now. New Lean work and documentation in this distribution are licensed under CC BY-NC-SA 4.0. See [LICENSE](LICENSE).

Earlier grants and third-party terms are preserved. See [NOTICE](NOTICE) and [source attribution](lean/THIRD_PARTY.md). The adapted Density.lean in lean/DrumShape/Proofs/ retains the Apache-2.0 license on the AndersonDiffusion proof from revision 1d96bbc455373e3233e2e5838fe1a37364af9c8b.
