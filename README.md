# The birational section conjecture holds over the rationals

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/CLXRR.OQEMS  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25558620  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25264206  
**Hexagon:** https://hexagonmath.org/2612.02654  

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_birational-section-conjecture-q/tree/v1.33/lean (checked with `lake comparator` using `nanoda` 0.4.32). 18 of 21 checked statements are proved unconditionally (uniqueness of the centre in Theorem 1.2, the norm-one torus descent, unit finiteness, and local-power separation of Section 3, the valuation prolongation and centre recovery of Section 3 and Appendix B.2, and 12 explicit algebraic and local calculations supporting Appendices A.1, A.5, and A.7, Lemma 5.1, equation 5.4, and Lemma 6.1), and 3 (the reduction of Theorem 1.2 to its existence half, the rational-value conclusion of Proposition 3.1 and equation 3.3, and the deduction of Theorem 1.2 from local data) are proved from the existence half of Theorem 1.2 for the first statement and the local-data hypotheses established outside Lean in Lemmas 2.1 and 2.3, equation 3.2, and Theorem 3.4 for the other two, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). The existence half of Theorem 1.2, Corollary 1.3, Lemmas 2.1 and 2.3, Theorem 3.4, and the arithmetic-geometric and modularity arguments of Sections 4–9 and Appendices A, C, and D are not formalized as stated.

## Repository layout

- `paper/goel_birational_section_conjecture_q_v2.pdf` — Preprint manuscript (`v2`, 23 pages).
- `paper/goel_birational_section_conjecture_q_v2.tex` — Complete standalone LaTeX source.
- `lean/` — Lean 4 formalization (`21` mapped declarations across `12` `.lean` files, `2,609` lines; start with [`lean/README.md`](lean/README.md) and [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md)).
- `comparator/` — Statements compared by `lake comparator`, with their configuration ([`comparator/README.md`](comparator/README.md)).

## Where each Lean statement appears in the paper

The Lean declaration names (for example `theorem1_*`, `sec9_1_*`) follow the numbering of an earlier draft of the paper.
This table maps them to the numbers printed in the posted paper,
*The birational section conjecture holds over the rationals* (first version, December 15, 2026).
In the paper, subsections, results and equations share one numbering sequence within each section.

| Lean names (earlier draft numbering) | Posted paper | Page |
|---|---|---|
| (1) the exact sequence | (1.1) | 1 |
| Theorem 1 (`theorem1_*`) | **Theorem 1.2**; Corollary 1.3 (hyperbolic curves) | 2 |
| K = Q(b), b² = −19 | (1.6) | 4 |
| Lemma 2.1 | **Lemmas 2.1 and 2.3** (equation (2.2)); proof of Lemma 2.3 in Appendix B.1 | 6, 18 |
| §9.1 descent (`sec9_1_*`) | **Section 3, Proposition 3.1** | 6 |
| (15) Kummer-local | **(3.2)** | 7 |
| (16) the value (`sec9_1_rational_value`) | **(3.3)** | 7 |
| Prop. 8.1 and (12) (premises of `theorem1_from_local_data`) | **Theorem 3.4 (i) and (ii)** (avoidance) | 7 |
| §9.2 recovery (`sec9_2_*`) | **Proof of Theorem 1.2 assuming Theorem 3.4** (end of Section 3) and **Appendix B.2** (valuation of the centre) | 7–8, 18 |
| Lemma 3.1 (the family) | Lemma 4.1 | 8 |
| §3.2 interpolation (3) (`sec3_2_*`) | **Appendix A.1, (A.3)**; Igusa invariants (A.2) | 15 |
| §3.1 residues; §3.3 CM fibres; §3.4 sextics | Appendix A.4; A.5 (sextic (A.6)); A.7 | 15–17 |
| Lemma 4.1, (4) (`sec4_2_*`) | Lemma 5.1, **(5.4)** | 8–9 |
| Lemma 5.1, (5), (6), (7) (`sec5_2_*`: Hensel, √2 ∈ Q₇) | Lemma 6.1, (6.2), (6.4), (6.5); the newform in §6.7; weight two in Appendix C.2 | 9–11, 19 |
| Prop. 6.1, (8) lattice, (9) isomorphism, (10) not CM | Proposition 7.1, **(7.3)**, **(7.2)**, **(7.5)** | 11–12 |
| Lemma 7.1; §7.1–7.2 and Lemma 7.2; (11) | Lemma 8.1; **Lemma 8.2**; (8.3); Lemma 8.4 | 12–13 |
| (13), (14) | (9.1), (9.2) | 13 |
| Serre–Tate steps | Lemmas D.3, D.4 | 21–22 |
| — | **Remark 10.3** (what the formalization covers) | 14 |

## Licensing

- **Preprint manuscript (`paper/`):** All rights reserved. Copyright (c) 2026 Dave Goel.
- **Lean 4 formalization and Lake Comparator files (`lean/`, `comparator/`):** Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [`LICENSE`](LICENSE) and [`lean/LICENSE`](lean/LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 09:07:18 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981296** (`2026-12-23 09:15:36 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
