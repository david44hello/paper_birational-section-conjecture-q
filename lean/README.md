# The birational section conjecture over the rational numbers — Lean 4

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_birational-section-conjecture-q).

This folder proves in Lean 4 the uniqueness half of the paper's Theorem 1, the recovery of the centre from a
rational place of the section's fixed field (§9.2), the descent on the norm-one torus that gives formula (16)
(§9.1), and selected computations of §§3, 4.2 and 5.2. Every result depends only on Lean's three
standard axioms. Theorem 1 itself is stated in Lean, and it is proved from the local data that the paper
obtains in Lemma 2.1, §7 and §8 (`theorem1_from_local_data`). Those steps use machinery that Lean's library
does not have (étale fundamental groups, abelian schemes, modularity, Faltings' and Tate's theorems), so they
are not formalized, and Theorem 1 is not proved in Lean.

What each result says, and what it takes as given: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

Install Lean with `elan`, then run in this folder:

```bash
lake build && lake env lean PrintAxioms.lean
```

Each line printed by the last command reads `... depends on axioms: [propext, Classical.choice, Quot.sound]`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
