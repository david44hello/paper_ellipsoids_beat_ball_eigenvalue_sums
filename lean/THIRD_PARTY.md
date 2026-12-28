# Source attribution

Dave Goel · Version 2

## Exponential approximation

`DrumShape/Proofs/Density.lean` adapts the proof of `exponentials_dense_proof` from [AndersonDiffusion, Proofs/Convergence.lean](https://github.com/david44hello/paper_anderson-quantum-diffusion-no-time-limit/blob/1d96bbc455373e3233e2e5838fe1a37364af9c8b/lean/AndersonDiffusion/Proofs/Convergence.lean). The full source file used for the extraction has SHA-256 `c3c34283a5106697670ecac95ed5dac1da36ef59ceede29f91b1e7a61494fc18`. The proof is isolated from the other convergence results. The imports and namespace have changed. The proof retains its Apache 2.0 license in both distributions. Copyright (C) Dave Goel 2026–now.

See [Apache 2.0](../third_party/LICENSE-AndersonDiffusion).

## Heat kernel

The 13 files in `third_party/PaperLib/Geometry/Riemannian/HeatKernel/` come from [Google DeepMind Formal Papers](https://github.com/google-deepmind/formal-papers/tree/da9b15ab8c9721efc19d9b9763e6ece65ddc7db7/PaperLib/Geometry/Riemannian/HeatKernel) at commit `da9b15ab8c9721efc19d9b9763e6ece65ddc7db7`. They retain their copyright, contributor notices and references. See [the Apache 2.0 licence](../third_party/LICENSE-PaperLib). This is the import closure of `DomainKernelProperties` within PaperLib. Twelve files are unchanged. `DomainMinimality.lean` extends the supersolution comparison to allow a compact negative region and require the differential inequality only in the open set. It retains the original comparison theorem as a consequence. The modification is marked in the file.

The 1,915 modules under `third_party/TauCeti/` are a source subset of [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/8da081f38942c3b2b4930ac863f772106d6ef9d8) at commit `8da081f38942c3b2b4930ac863f772106d6ef9d8`. They retain their contributor notices. In 35 files only the wording of comments changed. Each modified file is marked. See [the Apache 2.0 licence](../third_party/LICENSE-TauCeti). Both source subsets originally targeted Lean 4.37.0. Here they build from source on 4.37.1.

Lake fetches [Mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) on its original terms. The manifest records all Mathlib dependency revisions.
