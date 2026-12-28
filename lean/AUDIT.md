# Kernel axiom audit

Lean reported dependencies for 17 distinct declarations in 17 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 2.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `DrumShape.HeatSum.join_integral` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrumShape.HeatSum.lemma_8_2` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrumShape.HeatSum.local_estimate` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrumShape.HeatSum.separated_lower` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrumShape.cell_estimates` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrumShape.compactness_of_extraction` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrumShape.corollary_13_2` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrumShape.insertion_step` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrumShape.lemma_8_1` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrumShape.rellich_series` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrumShape.theorem_12_1` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrumShape.theorem_12_2` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrumShape.theorem_13_1` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrumShape.theorem_1_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrumShape.theorem_1_2` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrumShape.theorem_6_1` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrumShape.theorem_7_1_and_7_2` | 5, 6 | `Classical.choice`, `Quot.sound`, `propext` |
