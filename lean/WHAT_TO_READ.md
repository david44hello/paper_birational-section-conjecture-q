# What to read — `BirationalSectionQ`

This guide maps the Lean 4 formalization (Lean `v4.35.0`, Mathlib `v4.35.0`) to the paper
*The birational section conjecture over the rational numbers*. It says what is proved, what is not
formalized, where a Lean proof takes another route than the printed proof, and how the release was checked.

## 1. How the paper's objects are stated in Lean

All definitions are in `BirationalSectionQ/Defs/Core.lean`.

| Paper | Lean |
|---|---|
| the function field `ℚ(X)` of a smooth projective geometrically connected curve `X/ℚ` | a field `F` with `IsCurveFunctionField F`: finitely generated over `ℚ`, transcendence degree one, `ℚ` algebraically closed in `F` |
| `Ω`, `G_{ℚ(X)}` | `Omega F = AlgebraicClosure F`, `GalF F = Gal(Ω/F)` (Krull topology) |
| `ℚ̄ ⊂ Ω`, `G_ℚ` | `Qbar F` (elements of `Ω` algebraic over `ℚ`), `GalQ F = Gal(ℚ̄/ℚ)` (Krull topology) |
| a section `s` of (1) | a group homomorphism `s : GalQ F →* GalF F` with `IsSection F s`: `s σ` acts on `ℚ̄` as `σ` |
| a rational point `P ∈ X(ℚ)` | its valuation ring in `F`: `IsRationalPlace F A` (contains `ℚ`, not all of `F`, residue field `ℚ`) |
| "`s(G_ℚ)` lies in the stabilizer of an extension to `Ω` of the valuation of `P`" | `IsCentre F s A`: some valuation ring `W` of `Ω` over `A` is fixed by every `s σ` |
| Theorem 1 | `Theorem1` (a `Prop`); its existence half is `Theorem1Existence` |

For the function field of a smooth projective curve, the valuation rings described by `IsRationalPlace` are
exactly the local rings of the rational points, so the Lean statement of Theorem 1 says what the paper says.

## 2. What is proved

Every declaration below is in `BirationalSectionQ/Paper/Statements.lean`, is compared by `lake comparator`,
and depends only on Lean's three standard axioms.

**Theorem 1.**
- `theorem1_centre_unique` — the centre is unique: two rational points whose valuations both have extensions
  to `Ω` stabilized by `s(G_ℚ)` are equal. This holds for every field `F` of characteristic zero and every
  section `s` (continuity is not needed).
- `theorem1_of_existence` — Theorem 1 follows from its existence half.
- `sec9_2_unique_prolongation`, `sec9_2_centre_of_place` — §9.2: for a continuous section, a rational place
  of the fixed field `L = Ω^{s(G_ℚ)}` has exactly one prolongation to `Ω`, and its restriction to `F` is a
  centre of `s`.
- `theorem1_from_local_data` — Theorem 1 reduced to local data: if the elements of `L` have local values at
  the finite places of `ℚ(√-19)` that behave like evaluations at one place, and for every element of `L`
  outside `ℚ` these values are defined over `ℚ_p` and satisfy Proposition 8.1, (12) and (15), then `s` has
  exactly one centre. This is
  a conditional result. Its premises are the paper's Lemma 2.1, Proposition 8.1, (12) and (15), which are
  not formalized; it does not prove Theorem 1. The premises can be met: for `F = ℚ(T)`, use the
  coefficientwise Galois action on algebraic Puiseux series at `T = 0`. The fixed series have rational
  coefficients. At every finite place take the constant term for a series of nonnegative order and `∞` for a
  pole. Every resulting `z` is a single nonzero global value, equal to `1` at a pole; it gives every required
  power congruence and is a unit away from finitely many places.

**§9.1, the norm-one torus.**
- `sec9_1_descent` — from local units `z_v` (units at almost all places) and the Kummer condition (15), one
  global `z_*` equals every `z_v`. Proved for every number field with finitely many units.
- `sec9_1_units_finite` — `ℚ(√-19)` has finitely many units.
- `sec9_1_local_powers_separated` — in a completion at a finite place, a nonzero element that is an `n`-th
  power for every `n` equals `1`.
- `sec9_1_rational_value` — formula (16): if the local values of the parameter are defined over `ℚ_p` and
  satisfy Proposition 8.1, (12) and (15), then all local values are `∞` or all equal one rational number.

**§§3, 4.2, 5.2, the explicit steps.**
- `sec3_2_interpolation`, `sec3_2_values_at_zero`, `sec3_2_values_at_b` — the rational interpolation (3) and its
  values at `0` and `±b` (`j = -16/27` and `81/64`).
- `sec3_3_cubic_invariants` — the discriminants and `j`-invariants of the cubics `F₋₂₄`, `F₋₁₉`.
- `sec3_3_point_counts` — the point counts at `5` and `7` on the actual cubic models (`a₅ = 1`, `a₇ = -2`).
- `sec3_4_generic`, `sec3_4_comparison_at_81_64`, `sec3_4_generator_check` — the invariants `U`, `R`, `I`, `J`
  of §3.4.
- `sec4_2_auxiliary_primes` — arbitrarily large primes `q` with `-6` a square and `-19` a non-square mod `q`.
- `sec4_2_substitution_finite`, `sec4_2_substitution_fixes` — the substitution `h` in (4).
- `sec5_2_two_square_in_Q7` — `2` is a square in `ℚ_7`.

## 3. What is not formalized

- **The existence half of Theorem 1.** Its proof (§§2 and 4–8) uses étale fundamental groups of curves,
  abelian schemes and their Tate modules, modularity of two-dimensional Galois representations (Pan),
  Faltings' finiteness and semisimplicity theorems, Tate's theorems on abelian varieties over finite fields
  and on `p`-divisible groups, Serre–Tate theory and Hilbert schemes. Lean's library does not have this
  machinery, so these steps are not formalized. The premises of `sec9_1_rational_value` and
  `theorem1_from_local_data` — local values defined over `ℚ_p` (Lemma 2.1), (12) (§7), Proposition 8.1 (§8)
  and (15) (§9.1, from Lemma 2.1) — are hypotheses of those results, not proved.
- In §3: the sextic discriminants and their ratio `λ⁵` at `81/64`, and the identification of curves through
  Igusa invariants, are not formalized. The value `0` of the second substitution in (4) at `∞`, and the
  displayed formula in (16), are not part of the Lean statements.

## 4. Where the Lean proofs take another route

- `sec9_1_descent` uses only that the class group is finite, not that `ℚ(√-19)` has class number one, and it
  does not need the compatibility of the classes `c_n` for different `n`.
- `sec9_1_rational_value` gets rationality at a single place above `3` (where `-19` is not a square), not from
  the conjugation identity at split primes.
- `theorem1_centre_unique` separates two centres with a function whose values are `1` and `-1` and the
  square root of `-1`, where the paper uses the values `1` and `2` and the square root of `2`.
- `sec4_2_auxiliary_primes` takes the primes `q ≡ 97 (mod 456)` from Dirichlet's theorem and checks the two
  conditions by quadratic reciprocity.
- `sec5_2_two_square_in_Q7` uses Hensel's lemma.

## 5. How the release was checked

On a fresh checkout, with Lean `v4.35.0` and Mathlib `v4.35.0`, from an empty build directory:

- `lake build && lake env lean PrintAxioms.lean`: every result depends only on `propext`, `Classical.choice`
  and `Quot.sound`.
- `lake comparator` (see `../comparator/README.md`), in its standard mode, in its paranoid mode, and with the
  external kernel nanoda 0.4.32: the library proves exactly the statements of `comparator/Challenge.lean`.
- The compiled modules were replayed with `leanchecker`. Seven checks ran on the full declaration export,
  using `leanchecker`, `leanchecker-paranoid`, `lean4lean`, the bundled nanoda, nanoda 0.4.32, `con-leche` and
  `con-ron`.

All of these checker runs passed.
