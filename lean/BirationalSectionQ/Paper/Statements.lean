-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BirationalSectionQ.Defs.Core
import BirationalSectionQ.Proofs.Torus
import BirationalSectionQ.Proofs.AuxPrime
import BirationalSectionQ.Proofs.Uniqueness
import BirationalSectionQ.Proofs.Explicit
import BirationalSectionQ.Proofs.Prolongation
import BirationalSectionQ.Proofs.Reduction
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.NumberField.Units.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Galois.Basic

/-!
# Paper statements for "The birational section conjecture over the rational numbers"

One declaration per formalized claim, named by the paper's numbering.

* Theorem 1 is stated in full as `Theorem1` (in `Defs/Core.lean`). Its uniqueness half is proved
  here (`theorem1_centre_unique`), and `theorem1_of_existence` shows that Theorem 1 follows from its
  existence half. The existence half rests on §§2 and 4–8 (étale fundamental groups, abelian
  schemes, modularity, Faltings' finiteness, Tate's theorems, Serre–Tate theory, Hilbert schemes),
  machinery that Lean's library does not provide; it is not formalized.
* §9.1: the descent on the norm-one torus. From the local values of `z = (T - b)/(T + b)` (units
  almost everywhere, by (12)), Kummer compatibility (15) and Proposition 8.1, all local values of the
  parameter equal one rational value (16). The premises are formula (12) (§7), Proposition 8.1 (§8)
  and formula (15) (§9.1, from Lemma 2.1).
* §§4.2, 5.2: the auxiliary prime `q` and the substitution `h` in (4); `2` is a square modulo `7`.
-/

public section

namespace BirationalSectionQ

open IsDedekindDomain NumberField

/-! ### Theorem 1 -/

/-- **Theorem 1, uniqueness of the centre** (paper, §1 and the last paragraph of §9.2).
For any section `s` of (1) there is at most one rational point `P` such that `s(G_ℚ)` stabilizes
some extension to `Ω` of the valuation of `P`. (Here `F` is any field of characteristic zero and `s`
any group-homomorphism section; continuity is not needed.) -/
theorem theorem1_centre_unique (F : Type*) [Field F] [CharZero F]
    (s : GalQ F →* GalF F) (hs : IsSection F s)
    (A₁ A₂ : ValuationSubring F) (h₁ : IsCentre F s A₁) (h₂ : IsCentre F s A₂) :
    A₁ = A₂ := by
  exact theorem1_centre_unique_proved F s hs A₁ A₂ h₁ h₂

/-- **Theorem 1 reduces to its existence half**: with `theorem1_centre_unique`, the existence of a
centre gives Theorem 1. -/
theorem theorem1_of_existence (h : Theorem1Existence) : Theorem1 := by
  exact theorem1_of_existence_proved h

/-! ### §9.1: a rational place on the section field -/

/-- **§9.1, descent.** Let `K` be a number field with finitely many units. Let `z_v ∈ K_vˣ` be given
at every finite place, with `|z_v|_v = 1` for all but finitely many `v`, and suppose that for every
`n ≥ 1` some `c_n ∈ Kˣ` agrees with every `z_v` modulo `n`-th powers in `K_vˣ` (formula (15)). Then a
single `z_* ∈ Kˣ` equals `z_v` in every `K_v`. (The paper applies this to `K = ℚ(√-19)`.) -/
theorem sec9_1_descent {K : Type*} [Field K] [NumberField K] [Finite (𝓞 K)ˣ]
    (z : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ)
    (hfin : {v : HeightOneSpectrum (𝓞 K) | Valued.v ((z v : v.adicCompletion K)) ≠ 1}.Finite)
    (hkum : ∀ n : ℕ, 0 < n → ∃ c : Kˣ, ∀ v : HeightOneSpectrum (𝓞 K),
      ∃ y : (v.adicCompletion K)ˣ,
        (z v : v.adicCompletion K) = algebraMap K (v.adicCompletion K) (c : K) * (y : _) ^ n) :
    ∃ zs : Kˣ, ∀ v : HeightOneSpectrum (𝓞 K),
      (z v : v.adicCompletion K) = algebraMap K (v.adicCompletion K) (zs : K) := by
  exact sec9_1_descent_proved z hfin hkum

/-- **§9.1, the units of `K = ℚ(b)`, `b² = -19`, form a finite group.** -/
theorem sec9_1_units_finite {K : Type*} [Field K] [NumberField K] (b : K) (hb : b ^ 2 = -19)
    (hdeg : Module.finrank ℚ K = 2) : Finite (𝓞 K)ˣ := by
  exact sec9_1_units_finite_proved b hb hdeg

/-- **§9.1, separated local powers**: in the completion `K_v` of a number field at a finite place, a
nonzero element that is an `n`-th power for every `n ≥ 1` equals `1`. -/
theorem sec9_1_local_powers_separated {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : (v.adicCompletion K)ˣ)
    (h : ∀ n : ℕ, 0 < n → ∃ y : (v.adicCompletion K)ˣ, x = y ^ n) : x = 1 := by
  exact sec9_1_local_powers_separated_proved v x h

/-- **§9.1, formula (16).** Let `K = ℚ(b)` with `b² = -19`. Suppose that at every finite place `v`
of `K` a local value `ξ_v ∈ ℙ¹(K_v)` of the parameter `T` is given which is defined over `ℚ_p`, that
`ξ_v ∉ {b, -b}` (Proposition 8.1), that `z_v = (ξ_v - b)/(ξ_v + b)` is a unit for all but finitely
many `v` (formula (12)), and that for every `n ≥ 1` some `c_n ∈ Kˣ` agrees with every `z_v` modulo
`n`-th powers in `K_vˣ` (formula (15)). Then either every `ξ_v` is `∞`, or every `ξ_v` equals one and
the same rational number. -/
theorem sec9_1_rational_value {K : Type*} [Field K] [NumberField K] (b : K) (hb : b ^ 2 = -19)
    (hdeg : Module.finrank ℚ K = 2)
    (ξ : ∀ v : HeightOneSpectrum (𝓞 K), OnePoint (v.adicCompletion K))
    (hrat : ∀ v : HeightOneSpectrum (𝓞 K), IsQpRational v (ξ v))
    (hnohit : ∀ v : HeightOneSpectrum (𝓞 K),
      ξ v ≠ ((algebraMap K (v.adicCompletion K) b : v.adicCompletion K) : OnePoint _) ∧
      ξ v ≠ ((algebraMap K (v.adicCompletion K) (-b) : v.adicCompletion K) : OnePoint _))
    (hfin : {v : HeightOneSpectrum (𝓞 K) | Valued.v (zval b v (ξ v)) ≠ 1}.Finite)
    (hkum : ∀ n : ℕ, 0 < n → ∃ c : Kˣ, ∀ v : HeightOneSpectrum (𝓞 K),
      ∃ y : (v.adicCompletion K)ˣ,
        zval b v (ξ v) = algebraMap K (v.adicCompletion K) (c : K) * (y : _) ^ n) :
    ∃ q : OnePoint ℚ, ∀ v : HeightOneSpectrum (𝓞 K),
      ξ v = OnePoint.map (algebraMap ℚ (v.adicCompletion K)) q := by
  exact sec9_1_rational_value_proved b hb hdeg ξ hrat hnohit hfin hkum

/-! ### §9.2: recovering the centre from a rational place of the section field -/

/-- **§9.2, unique prolongation.** Let `L = Ω^{s(G_ℚ)}` be the fixed field of the image of a continuous
section `s`. A rational place `B` of `L` (a valuation ring containing `ℚ`, not all of `L`, with
residue field `ℚ`) has exactly one prolongation to `Ω`. -/
theorem sec9_2_unique_prolongation (F : Type*) [Field F] [CharZero F]
    (s : GalQ F →* GalF F) (hs : IsSection F s) (hc : Continuous s)
    (B : ValuationSubring (IntermediateField.fixedField s.range))
    (hB : IsRationalPlace (IntermediateField.fixedField s.range) B) :
    ∃! W : ValuationSubring (Omega F),
      W.comap (algebraMap (IntermediateField.fixedField s.range) (Omega F)) = B := by
  exact sec9_2_unique_prolongation_proved F s hs hc B hB

/-- **§9.2, a rational place of the section field gives a centre.** With `L` and `B` as above, the
restriction of `B` to `F` is a centre of `s` in the sense of Theorem 1. (The existence of such a `B`
is what §§2–9.1 and the start of §9.2 provide; that part is not formalized.) -/
theorem sec9_2_centre_of_place (F : Type*) [Field F] [CharZero F]
    (s : GalQ F →* GalF F) (hs : IsSection F s) (hc : Continuous s)
    (B : ValuationSubring (IntermediateField.fixedField s.range))
    (hB : IsRationalPlace (IntermediateField.fixedField s.range) B) :
    IsCentre F s (B.comap (algebraMap F (IntermediateField.fixedField s.range))) := by
  exact sec9_2_centre_of_place_proved F s hs hc B hB

/-- **Theorem 1 reduced to local data.** The premises use the paper's own local
evaluations (Lemma 2.1), avoidance (Proposition 8.1), finite support (12), and
Kummer comparisons (15). Their existence for a given section is not formalized.
This is a conditional reduction, not a proof of Theorem 1. The place operations
are needed only at one finite place of the quadratic field. -/
theorem theorem1_from_local_data (F : Type*) [Field F] [CharZero F]
    (hF : IsCurveFunctionField F)
    (s : GalQ F →* GalF F) (hs : IsSection F s) (hc : Continuous s)
    {K : Type*} [Field K] [NumberField K] (b : K) (hb : b ^ 2 = -19)
    (hdeg : Module.finrank ℚ K = 2)
    (ξ : IntermediateField.fixedField s.range →
      ∀ v : HeightOneSpectrum (𝓞 K), OnePoint (v.adicCompletion K))
    (w : HeightOneSpectrum (𝓞 K))
    (hconst : ∀ r : ℚ, ξ (r : IntermediateField.fixedField s.range) w =
      ((r : w.adicCompletion K) : OnePoint _))
    (hops : ∀ (x y : IntermediateField.fixedField s.range) (u t : w.adicCompletion K),
      ξ x w = (u : OnePoint _) → ξ y w = (t : OnePoint _) →
      ξ (x - y) w = ((u - t : w.adicCompletion K) : OnePoint _) ∧
      ξ (x * y) w = ((u * t : w.adicCompletion K) : OnePoint _))
    (hpole : ∀ x, ξ x w = OnePoint.infty → ξ x⁻¹ w = ((0 : w.adicCompletion K) : OnePoint _))
    (hlocal : ∀ x : IntermediateField.fixedField s.range, (∀ r : ℚ, x ≠ r) →
      (∀ v, IsQpRational v (ξ x v)) ∧
      (∀ v : HeightOneSpectrum (𝓞 K),
        ξ x v ≠ ((algebraMap K (v.adicCompletion K) b : v.adicCompletion K) : OnePoint _) ∧
        ξ x v ≠ ((algebraMap K (v.adicCompletion K) (-b) : v.adicCompletion K) : OnePoint _)) ∧
      {v : HeightOneSpectrum (𝓞 K) | Valued.v (zval b v (ξ x v)) ≠ 1}.Finite ∧
      (∀ n : ℕ, 0 < n → ∃ c : Kˣ, ∀ v : HeightOneSpectrum (𝓞 K),
        ∃ y : (v.adicCompletion K)ˣ,
          zval b v (ξ x v) = algebraMap K (v.adicCompletion K) (c : K) * (y : _) ^ n)) :
    ∃! A : ValuationSubring F, IsCentre F s A := by
  exact theorem1_from_local_data_proved F hF s hs hc b hb hdeg ξ w hconst hops hpole hlocal

/-! ### §3: the explicit computations -/

/-- **§3.2, formula (3).** With `a, y, t, z, j` as in (3) (and `a ≠ 0`): `z² - 2y² = t² + 16`, and the
two entries `-6j` and `-2(27j + 16)` of the generic obstruction formula equal `2(t² + 16)/9` and `2t²`.
(These are coefficient identities only; no quaternion class is asserted at a specialization.) -/
theorem sec3_2_interpolation {k : Type*} [Field k] [CharZero k] (u : k) (ha : interpA u ≠ 0) :
    interpZ u ^ 2 - 2 * interpY u ^ 2 = interpT u ^ 2 + 16 ∧
      -6 * interpJ u = 2 * (interpT u ^ 2 + 16) / 9 ∧
        -2 * (27 * interpJ u + 16) = 2 * interpT u ^ 2 := by
  exact sec3_2_interpolation_proved u ha

/-- **§3.2, the values at `u = 0`:** `(a, y, t, z) = (4, 0, 0, 4)` and `j = -16/27`. -/
theorem sec3_2_values_at_zero {k : Type*} [Field k] [CharZero k] :
    interpA (0 : k) = 4 ∧ interpY (0 : k) = 0 ∧ interpT (0 : k) = 0 ∧ interpZ (0 : k) = 4 ∧
      interpJ (0 : k) = -16 / 27 := by
  exact sec3_2_values_at_zero_proved

/-- **§3.2, the values at `u = b`, `b² = -19`** (so also at `u = -b`):
`(a, y, t, z) = (-b/2, 9/4, 13b/8, 9b/8)`, `j = 81/64`, and
`(13b/8)² + 16 = -2187/64 = (9b/8)² - 2(9/4)²`. -/
theorem sec3_2_values_at_b {k : Type*} [Field k] [CharZero k] (b : k) (hb : b ^ 2 = -19) :
    interpA b = -b / 2 ∧ interpY b = 9 / 4 ∧ interpT b = 13 * b / 8 ∧ interpZ b = 9 * b / 8 ∧
      interpJ b = 81 / 64 ∧ (13 * b / 8) ^ 2 + 16 = -2187 / 64 ∧
        (9 * b / 8) ^ 2 - 2 * (9 / 4) ^ 2 = -2187 / 64 := by
  exact sec3_2_values_at_b_proved b hb

/-- **§3.3, the cubics `F₋₂₄` (with `r = √2`) and `F₋₁₉` (with `b = √-19`).** Their discriminants are
`2¹⁴·3³` and `13824²`; the `j`-invariant formula gives `1728(1399 - 988√2)` for `F₋₂₄` and
`1728(1399 + 988√2)` for its reversed cubic, and `-96³` for `F₋₁₉` and for its reversed cubic. -/
theorem sec3_3_cubic_invariants {k : Type*} [Field k] [CharZero k] (r b : k) (hr : r ^ 2 = 2)
    (hb : b ^ 2 = -19) :
    cubicDisc (1 + r) (-3 * (7 - 3 * r)) (-3 * (7 + 3 * r)) (1 - r) = 2 ^ 14 * 3 ^ 3 ∧
      cubicJ (1 + r) (-3 * (7 - 3 * r)) (-3 * (7 + 3 * r)) (1 - r) = 1728 * (1399 - 988 * r) ∧
      cubicJ (1 - r) (-3 * (7 + 3 * r)) (-3 * (7 - 3 * r)) (1 + r) = 1728 * (1399 + 988 * r) ∧
      cubicDisc 2 (-3 * (1 + 9 * b)) (-3 * (1 - 9 * b)) 2 = 13824 ^ 2 ∧
      cubicJ 2 (-3 * (1 + 9 * b)) (-3 * (1 - 9 * b)) 2 = -96 ^ 3 ∧
      cubicJ 2 (-3 * (1 - 9 * b)) (-3 * (1 + 9 * b)) 2 = -96 ^ 3 := by
  exact sec3_3_cubic_invariants_proved r b hr hb

/-- **§3.3, point counts.** Reducing `F₋₁₉` modulo `5` (either root `b` of `b² = -19`), the curves
`y² = F₋₁₉(Z)` and `y² = (reversed F₋₁₉)(Z)` have `4` affine points over `𝔽₅`, so `a₅ = 5 - 4 = 1` and
`a₅² - 20 = -19`. Reducing `F₋₂₄` modulo `7` (either root `r` of `r² = 2`), both curves have `9` affine
points over `𝔽₇`, so `a₇ = 7 - 9 = -2` and `a₇² - 28 = -24`. (Each curve has one point at infinity.) -/
theorem sec3_3_point_counts :
    (∀ b : ZMod 5, b ^ 2 = -19 →
      (Finset.univ.filter (fun P : ZMod 5 × ZMod 5 =>
        P.2 ^ 2 = 2 * P.1 ^ 3 - 3 * (1 + 9 * b) * P.1 ^ 2 - 3 * (1 - 9 * b) * P.1 + 2)).card = 4 ∧
      (Finset.univ.filter (fun P : ZMod 5 × ZMod 5 =>
        P.2 ^ 2 = 2 * P.1 ^ 3 - 3 * (1 - 9 * b) * P.1 ^ 2 - 3 * (1 + 9 * b) * P.1 + 2)).card = 4) ∧
    (∀ r : ZMod 7, r ^ 2 = 2 →
      (Finset.univ.filter (fun P : ZMod 7 × ZMod 7 =>
        P.2 ^ 2 = (1 + r) * P.1 ^ 3 - 3 * (7 - 3 * r) * P.1 ^ 2 - 3 * (7 + 3 * r) * P.1
          + (1 - r))).card = 9 ∧
      (Finset.univ.filter (fun P : ZMod 7 × ZMod 7 =>
        P.2 ^ 2 = (1 - r) * P.1 ^ 3 - 3 * (7 + 3 * r) * P.1 ^ 2 - 3 * (7 - 3 * r) * P.1
          + (1 + r))).card = 9) := by
  exact sec3_3_point_counts_proved

/-- **§3.4, generic values for `G`.** On `v² = 9x - 32`, `x = s²`: `U(G) = (1152/5)(6 - x)` and
`R(G) = (192/25)(12 + 22s + 3x, v(s - 3), x - 12, v(-s - 3), 12 - 22s + 3x)`. -/
theorem sec3_4_generic {k : Type*} [Field k] [CharZero k] (s v : k)
    (hv : v ^ 2 = 9 * s ^ 2 - 32) :
    sexticU (sexticG s v) = 1152 / 5 * (6 - s ^ 2) ∧
      sexticR (sexticG s v) = (192 / 25 : k) • ![12 + 22 * s + 3 * s ^ 2, v * (s - 3), s ^ 2 - 12,
        v * (-s - 3), 12 - 22 * s + 3 * s ^ 2] := by
  exact sec3_4_generic_proved s v hv

/-- **§3.4, the comparison at `j = 81/64`** (`x = s² = -243/32`). `U(G) = 3132`, `U(G') = 1856`
(ratio `λ = 27/16`); after dividing `R(G)` by `λ` and both quartics by `32/75` they are
`(-115 + 704s/3, 32v(s - 3)/3, -209, 32v(-s - 3)/3, -115 - 704s/3)` and
`(-867 + 27b, 0, -430, 0, -867 - 27b)`, and both have `I = 1320240`, `J = -249675200`. -/
theorem sec3_4_comparison_at_81_64 {k : Type*} [Field k] [CharZero k] (s v b : k)
    (hs : s ^ 2 = -243 / 32) (hv : v ^ 2 = 9 * s ^ 2 - 32) (hb : b ^ 2 = -19) :
    sexticU (sexticG s v) = 3132 ∧ sexticU (sexticGprime b) = 1856 ∧
      (75 / 32 * (16 / 27) : k) • sexticR (sexticG s v) =
        ![-115 + 704 * s / 3, 32 * v * (s - 3) / 3, -209, 32 * v * (-s - 3) / 3, -115 - 704 * s / 3] ∧
      (75 / 32 : k) • sexticR (sexticGprime b) = ![-867 + 27 * b, 0, -430, 0, -867 - 27 * b] ∧
      quartI ((75 / 32 * (16 / 27) : k) • sexticR (sexticG s v)) = 1320240 ∧
      quartJ ((75 / 32 * (16 / 27) : k) • sexticR (sexticG s v)) = -249675200 ∧
      quartI ((75 / 32 : k) • sexticR (sexticGprime b)) = 1320240 ∧
      quartJ ((75 / 32 : k) • sexticR (sexticGprime b)) = -249675200 := by
  exact sec3_4_comparison_at_81_64_proved s v b hs hv hb

/-- **§3.4, the check that `I, J` complete the generators.** For the sextic with binomial
coordinates `a₀ = a₆ = 1`, `a₃² = 1/10` and the others zero: `U = 0`, `R = (0, 0, 3/5, 0, 0)`, and
`I, J` are both nonzero. -/
theorem sec3_4_generator_check {k : Type*} [Field k] [CharZero k] (a₃ : k) (h : a₃ ^ 2 = 1 / 10) :
    sexticU ![1, 0, 0, 20 * a₃, 0, 0, 1] = 0 ∧
      sexticR ![1, 0, 0, 20 * a₃, 0, 0, 1] = ![0, 0, 3 / 5, 0, 0] ∧
      quartI (sexticR ![1, 0, 0, 20 * a₃, 0, 0, 1]) ≠ 0 ∧
      quartJ (sexticR ![1, 0, 0, 20 * a₃, 0, 0, 1]) ≠ 0 := by
  exact sec3_4_generator_check_proved a₃ h

/-! ### §§4.2, 5.2: the auxiliary prime and the substitution -/

/-- **§4.2, the auxiliary prime.** There are arbitrarily large primes `q` with `-6` a square and `-19`
not a square modulo `q`. For `q > 19` this says that `q` splits in `ℚ(√-6)` and is inert in
`ℚ(√-19)`, so `q` can be taken outside any finite set of exclusions. -/
theorem sec4_2_auxiliary_primes (N : ℕ) :
    ∃ q > N, q.Prime ∧ IsSquare ((-6 : ℤ) : ZMod q) ∧ ¬ IsSquare ((-19 : ℤ) : ZMod q) := by
  exact sec4_2_auxiliary_primes_proved N

/-- **§4.2, formula (4), finite branch.** If `-19` is not a square modulo the prime `q`, then for
every `x ∈ ℚ_q` we have `x² + 19 ≠ 0`, and some rational `c` makes `h(x) = x + c(x² + 19)` lie in
`qℤ_q`. -/
theorem sec4_2_substitution_finite (q : ℕ) [Fact q.Prime]
    (hq : ¬ IsSquare ((-19 : ℤ) : ZMod q)) (x : ℚ_[q]) :
    x ^ 2 + 19 ≠ 0 ∧ ∃ c : ℚ, ‖x + (c : ℚ_[q]) * (x ^ 2 + 19)‖ < 1 := by
  exact sec4_2_substitution_finite_proved q hq x

/-- **§4.2, formula (4), the fixed values.** Both substitutions `h(T) = T + c(T² + 19)` and (at
`x_q = ∞`) `h(T) = T/(1 + T² + 19)` fix `b` and `-b` when `b² = -19`. That the second sends `∞` to
`0 ∈ qℤ_q` (its denominator has the larger degree) is not part of this statement. -/
theorem sec4_2_substitution_fixes {k : Type*} [Field k] (b c : k) (hb : b ^ 2 = -19) :
    b + c * (b ^ 2 + 19) = b ∧ -b + c * ((-b) ^ 2 + 19) = -b ∧
      b / (1 + b ^ 2 + 19) = b ∧ -b / (1 + (-b) ^ 2 + 19) = -b := by
  exact sec4_2_substitution_fixes_proved b c hb

/-- **§5.2.** `2` is a square in `ℚ_7` (it is a square modulo `7`), so `ℚ(√2)` embeds in `ℚ_7`. -/
theorem sec5_2_two_square_in_Q7 : ∃ r : ℚ_[7], r ^ 2 = 2 := by
  exact sec5_2_two_square_in_Q7_proved

end BirationalSectionQ
