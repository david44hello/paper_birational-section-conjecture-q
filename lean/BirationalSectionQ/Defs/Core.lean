-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Tactic.NormNum.Prime

/-!
# Definitions for "The birational section conjecture over the rational numbers"

This file contains every definition that the statements in `Paper/Statements.lean` use.

* Galois side (paper, §1, sequence (1)): for a field `F` of characteristic zero (the function field
  `ℚ(X)`), `Omega F` is an algebraic closure of `F`, `GalF F = Gal(Ω/F)`, `Qbar F` is the field of
  algebraic numbers inside `Ω`, and `GalQ F = Gal(ℚ̄/ℚ)` acts on it. A section of (1) is a group
  homomorphism `s : GalQ F →* GalF F` such that `s σ` acts on algebraic numbers as `σ` does
  (`IsSection`). This is exactly the condition that `s` composed with restriction is the identity.
* Points: a rational point `P ∈ X(ℚ)` of the smooth projective curve `X` is recorded through its
  valuation ring in `F = ℚ(X)`: a valuation subring that contains `ℚ`, is not all of `F`, and has
  residue field `ℚ` (`IsRationalPlace`). For the function field of a smooth projective geometrically
  connected curve over `ℚ` these are exactly the local rings of the rational points.
* `IsCentre s A`: some valuation ring of `Ω` lying over `A` is stabilized by every `s σ`. This is the
  paper's "contained in the stabilizer of some extension to `Ω` of the valuation of `P`".
* Section 9.1: the function `z = (T - b)/(T + b)` at a local value in `ℙ¹(K_v)`, and the predicate
  that a local value is defined over `ℚ_p` (it is `∞` or lies in the closure of `ℚ` in `K_v`).
-/

@[expose] public section

namespace BirationalSectionQ

open IsDedekindDomain

section Galois

variable (F : Type*) [Field F] [CharZero F]

/-- `Ω`: a fixed algebraic closure of the function field `F = ℚ(X)` (paper, §1). -/
abbrev Omega : Type _ := AlgebraicClosure F

/-- `G_F = Gal(Ω/F)`, the absolute Galois group of `F` (Krull topology). -/
abbrev GalF : Type _ := Omega F ≃ₐ[F] Omega F

/-- `ℚ̄ ⊆ Ω`: the subfield of `Ω` of elements algebraic over `ℚ` (paper, §1). -/
noncomputable abbrev Qbar : IntermediateField ℚ (Omega F) := algebraicClosure ℚ (Omega F)

/-- `G_ℚ = Gal(ℚ̄/ℚ)`, realized on the algebraic numbers inside `Ω` (Krull topology). -/
abbrev GalQ : Type _ := Qbar F ≃ₐ[ℚ] Qbar F

/-- `s` is a section of the restriction map `G_F → G_ℚ` of sequence (1): every `s σ` acts on the
algebraic numbers in `Ω` exactly as `σ` does. -/
def IsSection (s : GalQ F →* GalF F) : Prop :=
  ∀ (σ : GalQ F) (x : Qbar F), s σ (x : Omega F) = ((σ x : Qbar F) : Omega F)

/-- `A` is the valuation ring of a rational point: a valuation subring of `F` that contains `ℚ`,
is not all of `F`, and has residue field `ℚ` (every element of `A` is congruent to a rational
number modulo the maximal ideal `A.nonunits`). -/
structure IsRationalPlace (A : ValuationSubring F) : Prop where
  contains_rat : ∀ q : ℚ, (q : F) ∈ A
  ne_top : A ≠ ⊤
  residue_rat : ∀ a ∈ A, ∃ q : ℚ, a - (q : F) ∈ A.nonunits

/-- Theorem 1's condition on `P`: `A` is the valuation ring of a rational point and some valuation
ring `W` of `Ω` lying over `A` is stabilized by every element of `s(G_ℚ)`. -/
def IsCentre (s : GalQ F →* GalF F) (A : ValuationSubring F) : Prop :=
  IsRationalPlace F A ∧ ∃ W : ValuationSubring (Omega F),
    W.comap (algebraMap F (Omega F)) = A ∧
      ∀ σ : GalQ F, s σ ∈ ValuationSubring.decompositionSubgroup F W

/-- `F` is the function field of a smooth projective geometrically connected curve over `ℚ`:
finitely generated over `ℚ`, of transcendence degree one, and with `ℚ` algebraically closed in `F`. -/
structure IsCurveFunctionField : Prop where
  fg : ∃ S : Finset F, IntermediateField.adjoin ℚ (S : Set F) = ⊤
  trdeg_one : Algebra.trdeg ℚ F = 1
  rat_alg_closed : ∀ a : F, IsAlgebraic ℚ a → ∃ q : ℚ, (q : F) = a

end Galois

/-- Theorem 1 of the paper, stated in full: for the function field `F` of every smooth projective
geometrically connected curve over `ℚ` and every continuous section `s` of (1) there is a unique
rational point whose valuation has an extension to `Ω` stabilized by `s(G_ℚ)`. -/
def Theorem1 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F], IsCurveFunctionField F →
    ∀ s : GalQ F →* GalF F, Continuous s → IsSection F s →
      ∃! A : ValuationSubring F, IsCentre F s A

/-- The existence half of Theorem 1. -/
def Theorem1Existence : Prop :=
  ∀ (F : Type) [Field F] [CharZero F], IsCurveFunctionField F →
    ∀ s : GalQ F →* GalF F, Continuous s → IsSection F s →
      ∃ A : ValuationSubring F, IsCentre F s A

section Torus

variable {K : Type*} [Field K] [NumberField K]

open NumberField

/-- Section 9.1: `z = (T - b)/(T + b)` evaluated at a local value `ξ ∈ ℙ¹(K_v)`, with the value `1`
at `ξ = ∞`. -/
noncomputable def zval (b : K) (v : HeightOneSpectrum (𝓞 K))
    (ξ : OnePoint (v.adicCompletion K)) : v.adicCompletion K :=
  OnePoint.elim ξ 1 (fun y => (y - algebraMap K (v.adicCompletion K) b) /
    (y + algebraMap K (v.adicCompletion K) b))

/-- A local value `ξ ∈ ℙ¹(K_v)` is defined over `ℚ_p`: it is `∞` or it lies in the closure of `ℚ`
inside `K_v` (that closure is the image of `ℚ_p`, where `v` lies over `p`). -/
def IsQpRational (v : HeightOneSpectrum (𝓞 K)) (ξ : OnePoint (v.adicCompletion K)) : Prop :=
  ξ = OnePoint.infty ∨ ∃ y : v.adicCompletion K, ξ = (y : OnePoint (v.adicCompletion K)) ∧
    y ∈ closure (Set.range (algebraMap ℚ (v.adicCompletion K)))

end Torus

section Explicit

variable {k : Type*} [Field k]

/-! ### §3.2: the rational interpolation (3) -/

/-- `a = 4(1 + u²/19) - u/2` (§3.2). -/
def interpA (u : k) : k := 4 * (1 + u ^ 2 / 19) - u / 2
/-- `y = -9u²/76` (§3.2). -/
def interpY (u : k) : k := -9 * u ^ 2 / 76
/-- `t = (16 + 2y² - a²)/(2a)` (formula (3)). -/
def interpT (u : k) : k := (16 + 2 * interpY u ^ 2 - interpA u ^ 2) / (2 * interpA u)
/-- `z = a + t` (formula (3)). -/
def interpZ (u : k) : k := interpA u + interpT u
/-- `j = -(t² + 16)/27` (formula (3)). -/
def interpJ (u : k) : k := -(interpT u ^ 2 + 16) / 27

/-! ### §3.3: cubics `F = AZ³ + BZ² + CZ + D` -/

/-- The discriminant of the cubic `AZ³ + BZ² + CZ + D`. -/
def cubicDisc (A B C D : k) : k :=
  B ^ 2 * C ^ 2 - 4 * A * C ^ 3 - 4 * B ^ 3 * D - 27 * A ^ 2 * D ^ 2 + 18 * A * B * C * D
/-- The paper's formula `256(B² - 3AC)³/(A² disc F)` for the `j`-invariant of `y² = F(Z)` (§3.3). -/
def cubicJ (A B C D : k) : k := 256 * (B ^ 2 - 3 * A * C) ^ 3 / (A ^ 2 * cubicDisc A B C D)

/-! ### §3.4: invariants of binary sextics, in binomial coordinates -/

/-- Binomial coordinates `a_i = c_i / binom(6, i)` of a sextic with coefficients `c_0, …, c_6` in
descending order. -/
def binCoord (c : Fin 7 → k) (i : Fin 7) : k := c i / (Nat.choose 6 i : k)
/-- The sextic in reverse order (`a_i ↦ a_{6-i}`). -/
def revCoord (a : Fin 7 → k) (i : Fin 7) : k := a (Fin.rev i)
/-- `U = 2a₀a₆ - 12a₁a₅ + 30a₂a₄ - 20a₃²` (the sixth transvectant, §3.4). -/
def sexticU (c : Fin 7 → k) : k :=
  2 * binCoord c 0 * binCoord c 6 - 12 * binCoord c 1 * binCoord c 5
    + 30 * binCoord c 2 * binCoord c 4 - 20 * binCoord c 3 ^ 2
/-- `R₀ = 2(a₀a₄ - 4a₁a₃ + 3a₂²)` (§3.4). -/
def quartR0 (a : Fin 7 → k) : k := 2 * (a 0 * a 4 - 4 * a 1 * a 3 + 3 * a 2 ^ 2)
/-- `R₁ = a₀a₅ - 3a₁a₄ + 2a₂a₃` (§3.4). -/
def quartR1 (a : Fin 7 → k) : k := a 0 * a 5 - 3 * a 1 * a 4 + 2 * a 2 * a 3
/-- `R₂ = (a₀a₆ - 9a₂a₄ + 8a₃²)/3` (§3.4). -/
def quartR2 (a : Fin 7 → k) : k := (a 0 * a 6 - 9 * a 2 * a 4 + 8 * a 3 ^ 2) / 3
/-- The quartic `R = (R₀, R₁, R₂, R₃, R₄)` (fourth transvectant, §3.4); `R₃, R₄` come from `R₁, R₀` of
the reversed sextic. -/
def sexticR (c : Fin 7 → k) : Fin 5 → k :=
  ![quartR0 (binCoord c), quartR1 (binCoord c), quartR2 (binCoord c),
    quartR1 (revCoord (binCoord c)), quartR0 (revCoord (binCoord c))]
/-- `I = R₀R₄ - 4R₁R₃ + 3R₂²` (§3.4). -/
def quartI (R : Fin 5 → k) : k := R 0 * R 4 - 4 * R 1 * R 3 + 3 * R 2 ^ 2
/-- `J = R₀R₂R₄ + 2R₁R₂R₃ - R₂³ - R₀R₃² - R₄R₁²` (§3.4). -/
def quartJ (R : Fin 5 → k) : k :=
  R 0 * R 2 * R 4 + 2 * R 1 * R 2 * R 3 - R 2 ^ 3 - R 0 * R 3 ^ 2 - R 4 * R 1 ^ 2
/-- The rescaled sextic `G` of §3.3 (coefficients of `X⁶, …, X⁰`), with `s = s₀`, `v = v₀`. -/
def sexticG (s v : k) : Fin 7 → k :=
  ![-4 + 3 * s, 6 * v, 3 * (28 + 9 * s), -4 * v, 3 * (28 - 9 * s), 6 * v, -(4 + 3 * s)]
/-- `G'`: the homogenization of `F₋₁₉(X²)` (§3.4), coefficients of `X⁶, …, X⁰`. -/
def sexticGprime (b : k) : Fin 7 → k := ![2, 0, -3 * (1 + 9 * b), 0, -3 * (1 - 9 * b), 0, 2]

end Explicit

/-- `7` is prime (so that `ℚ_[7]` is available in §5.2). -/
instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

end BirationalSectionQ
