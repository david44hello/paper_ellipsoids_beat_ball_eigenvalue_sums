# Drums with the Best Tone Averages Become Round, yet in 3D and Higher Ellipsoids Beat the Ball at Almost Every Eigenvalue Sum

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-28)  
**Permanent record:** https://mathpreprints.org/QHQMS.ZRJGD  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25708388  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25651651

## Abstract

Which drums of a given volume have the best averages of tones? Here a drum is an open set, its tones are the Dirichlet eigenvalues of the Laplacian, and the averages are Riesz means: the sum, over all eigenvalues below a given energy, of a fixed power of the difference between that energy and the eigenvalue. In dimension d ≥ 2, for each power from 19/20 inclusive to one exclusive, we obtain two terms of the high-energy expansion of the supremum over all open sets of volume one, and we express the second coefficient as a limit of cell formulas. Sets whose Riesz mean falls short of the supremum by less in order than the second term approach a ball in measure up to translation. The expansion and convergence extend to every order strictly above the critical order for the sharp semiclassical bound. Yet in dimension d ≥ 3, for each sufficiently large N a single ellipsoid of the same volume as the ball has a smaller sum of the first n eigenvalues for all but O(N^(2/d)) ranks n ≤ N. In these same dimensions, on a positive fraction of each large energy interval [L, 2L], an ellipsoid depending on the energy has a larger order-one Riesz mean than the ball, and this mean initially decreases under volume-preserving mean curvature flow. In the plane a perturbation of the disk lowers the sum of the first ten eigenvalues. These examples disprove the comparison and monotonicity assertions of Alexa (arXiv:2512.08966v4).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_ellipsoids_beat_ball_eigenvalue_sums/tree/main/lean

Eight Lean declarations cover nine main results, verified in Lean 4 with `lake comparator` against `lean/RegistryChallenge.lean` and independently checked with `nanoda 0.4.32` using only Lean's three standard axioms. Theorems 7.1 and 7.2 share a proof. All nine results are proved given explicit mathematical hypotheses. The external inputs are not proved here; they include spectral resolution and shape derivatives for the deformations, Berger’s disk perturbation formulas, Riesz and heat estimates for the profile argument, and geometric measure theory for the limiting domains. The [Lean overview](lean/README.md) identifies the inputs to each result, the checks, and the scope of the supporting estimates.

Theorem numbers as in version 2 of the paper.

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_ellipsoids_beat_ball_eigenvalue_sums/

## Contents

- `paper/ellipsoids_beat_ball_eigenvalue_sums_v3.pdf`: the paper (v3, 23 pages).
- `paper/ellipsoids_beat_ball_eigenvalue_sums_v3.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization (see [`lean/README.md`](lean/README.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv)).
- `LICENSE`, `NOTICE`, `third_party/`: license terms and preserved third-party/earlier-source attributions.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- New Lean 4 files and repository documentation (`lean/` and root documentation): Copyright (C) Dave Goel 2026–now. All rights reserved (see [LICENSE](LICENSE)). Earlier grants and third-party terms are preserved: the adapted `lean/DrumShape/Proofs/Density.lean` retains the Apache License 2.0 of revision `1d96bbc455373e3233e2e5838fe1a37364af9c8b`, and third-party sources retain their original licenses (see [NOTICE](NOTICE), [`lean/THIRD_PARTY.md`](lean/THIRD_PARTY.md), and `third_party/`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_ellipsoids_beat_ball_eigenvalue_sums/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_ellipsoids_beat_ball_eigenvalue_sums/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 09:05:19 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981672** (`2026-12-26 09:56:17 UTC`)
- **`v2-lean`** — [`timestamps/v2-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_ellipsoids_beat_ball_eigenvalue_sums/blob/main/timestamps/v2-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_ellipsoids_beat_ball_eigenvalue_sums/blob/main/timestamps/v2-lean/SHA256SUMS.txt) (2172 files: `lean/`) | RFC 3161 (DigiCert): `2026-12-28 06:50:43 UTC` (verified) | Bitcoin (OpenTimestamps): submitted `2026-12-28 06:50 UTC`
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_ellipsoids_beat_ball_eigenvalue_sums/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_ellipsoids_beat_ball_eigenvalue_sums/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 20:18:34 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981734** (`2026-12-26 20:39:43 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_ellipsoids_beat_ball_eigenvalue_sums/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_ellipsoids_beat_ball_eigenvalue_sums/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 08:25:45 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981970** (`2026-12-28 08:30:22 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
