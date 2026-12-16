-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BirationalSectionQ.Defs.Core
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# Theorem 1: uniqueness of the centre

Proofs of `theorem1_centre_unique` and `theorem1_of_existence` (paper, last paragraph of §9.2),
made elementary.

* Two rational places `A₁ ≤ A₂` are equal (a coarsening has the smaller maximal ideal, and both
  residue fields are `ℚ`).
* If `A₁ ≠ A₂`, some `u ∈ F` lies in the maximal ideal of `A₁` and outside `A₂`. Put
  `f = (1 - u)/(1 + u)`: then `f ≡ 1` at `A₁` and `f ≡ -1` at `A₂`. Take `r ∈ Ω` with `r² = f`.
* At `W₁` (over `A₁`): every `s σ` fixes `r`, since `s σ r = -r` would swap the two residue classes
  `r ≡ ±1`, forcing `2` into the maximal ideal.
* At `W₂` (over `A₂`): `r ≡ ±i` with `i² = -1`, `i ∈ ℚ̄`. A `σ₀ ∈ G_ℚ` with `σ₀ i = -i` gives
  `s σ₀ r = r` and `s σ₀ i = -i`, which again swaps the two classes and puts `2i` in the maximal
  ideal. Contradiction.
-/

public section

namespace BirationalSectionQ

open IsDedekindDomain NumberField Polynomial
open scoped Pointwise

/-! ### Elementary facts about valuation subrings -/

section ValuationFacts

variable {K : Type*} [Field K]

/-- A valuation subring contains every element whose square it contains. -/
theorem mem_of_sq_mem (W : ValuationSubring K) {x : K} (hx : x ^ 2 ∈ W) : x ∈ W := by
  rcases W.mem_or_inv_mem x with h | h
  · exact h
  · by_cases h0 : x = 0
    · rw [h0]; exact W.zero_mem
    · have hx' : x = x ^ 2 * x⁻¹ := by field_simp
      rw [hx']
      exact mul_mem hx h

/-- The maximal ideal absorbs multiplication by elements of the ring. -/
theorem mul_mem_nonunits (W : ValuationSubring K) {c y : K} (hc : c ∈ W)
    (hy : y ∈ W.nonunits) : c * y ∈ W.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at hy ⊢
  rw [← W.valuation_le_one_iff] at hc
  rw [map_mul]
  calc W.valuation c * W.valuation y ≤ 1 * W.valuation y := by gcongr
    _ = W.valuation y := one_mul _
    _ < 1 := hy

/-- The maximal ideal is prime. -/
theorem mem_nonunits_or_of_mul (W : ValuationSubring K) {x y : K} (hx : x ∈ W) (hy : y ∈ W)
    (hxy : x * y ∈ W.nonunits) : x ∈ W.nonunits ∨ y ∈ W.nonunits := by
  simp only [ValuationSubring.mem_nonunits_iff] at hxy ⊢
  rw [← W.valuation_le_one_iff] at hx hy
  rw [map_mul] at hxy
  by_contra h
  rw [not_or, not_lt, not_lt] at h
  have h1 : W.valuation x = 1 := le_antisymm hx h.1
  have h2 : W.valuation y = 1 := le_antisymm hy h.2
  rw [h1, h2, one_mul] at hxy
  exact lt_irrefl _ hxy

/-- A nonzero element whose inverse lies in the ring is not in the maximal ideal. -/
theorem not_mem_nonunits_of_inv_mem (W : ValuationSubring K) {x : K} (hx : x ≠ 0)
    (hinv : x⁻¹ ∈ W) : x ∉ W.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or]
  rintro (h | h)
  · exact hx h
  · exact h hinv

theorem two_mem (W : ValuationSubring K) : (2 : K) ∈ W := by
  have h := add_mem W.one_mem W.one_mem
  rwa [one_add_one_eq_two] at h

/-- `1 + y` is a unit when `y` is in the maximal ideal: it is nonzero and its inverse is in `W`. -/
theorem one_add_unit (W : ValuationSubring K) {y : K} (hy : y ∈ W.nonunits) :
    1 + y ≠ 0 ∧ (1 + y)⁻¹ ∈ W := by
  have hnot : 1 + y ∉ W.nonunits := by
    intro h
    have h1 : (1 + y) - y ∈ W.nonunits := W.nonunits.sub_mem h hy
    rw [add_sub_cancel_right, ValuationSubring.mem_nonunits_iff, map_one] at h1
    exact lt_irrefl _ h1
  rw [ValuationSubring.mem_nonunits_iff_or, not_or, not_not] at hnot
  exact hnot

end ValuationFacts

/-! ### Automorphisms stabilizing a valuation subring -/

section Stabilizer

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

theorem mem_iff_of_mem_decompositionSubgroup {W : ValuationSubring K} {g : K ≃ₐ[F] K}
    (hg : g ∈ W.decompositionSubgroup F) (x : K) : g x ∈ W ↔ x ∈ W := by
  have hgW : g • W = W := hg
  calc g x ∈ W ↔ g • x ∈ g • W := by rw [hgW]; rfl
    _ ↔ x ∈ W := ValuationSubring.smul_mem_pointwise_smul_iff

theorem mem_nonunits_iff_of_mem_decompositionSubgroup {W : ValuationSubring K} {g : K ≃ₐ[F] K}
    (hg : g ∈ W.decompositionSubgroup F) (x : K) : g x ∈ W.nonunits ↔ x ∈ W.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀,
    mem_iff_of_mem_decompositionSubgroup hg, map_eq_zero_iff g g.injective]

/-- The key contradiction. Suppose `r² ≡ a²` modulo the maximal ideal of `W`, `2a` is a unit, and an
automorphism `g` stabilizing `W` exchanges the classes of `r - a` and `r + a` (up to sign). Then the
two classes cannot both be in the maximal ideal, but primality puts one there and `g` the other. -/
theorem false_of_swap {W : ValuationSubring K} {g : K ≃ₐ[F] K}
    (hg : g ∈ W.decompositionSubgroup F) {r a : K} (hr : r ∈ W) (ha : a ∈ W)
    (h2a : 2 * a ∉ W.nonunits) (hsq : r ^ 2 - a ^ 2 ∈ W.nonunits)
    (h1 : g (r - a) ∈ W.nonunits ↔ r + a ∈ W.nonunits)
    (h2 : g (r + a) ∈ W.nonunits ↔ r - a ∈ W.nonunits) : False := by
  have hprod : (r - a) * (r + a) ∈ W.nonunits := by
    rw [show (r - a) * (r + a) = r ^ 2 - a ^ 2 by ring]
    exact hsq
  have hboth : r - a ∈ W.nonunits ∧ r + a ∈ W.nonunits := by
    rcases mem_nonunits_or_of_mul W (sub_mem hr ha) (add_mem hr ha) hprod with h | h
    · exact ⟨h, h1.mp ((mem_nonunits_iff_of_mem_decompositionSubgroup hg _).mpr h)⟩
    · exact ⟨h2.mp ((mem_nonunits_iff_of_mem_decompositionSubgroup hg _).mpr h), h⟩
  apply h2a
  have h3 : (r + a) - (r - a) ∈ W.nonunits := W.nonunits.sub_mem hboth.2 hboth.1
  rwa [show (r + a) - (r - a) = 2 * a by ring] at h3

end Stabilizer

/-! ### Rational places -/

section Places

variable {F : Type*} [Field F]

/-- Two rational places are equal or incomparable. -/
theorem isRationalPlace_eq_of_le {A₁ A₂ : ValuationSubring F} (h₁ : IsRationalPlace F A₁)
    (h₂ : IsRationalPlace F A₂) (hle : A₁ ≤ A₂) : A₁ = A₂ := by
  refine le_antisymm hle fun x hx => ?_
  obtain ⟨q, hq⟩ := h₂.residue_rat x hx
  have h : x - (q : F) ∈ A₁.nonunits := ValuationSubring.nonunits_le_nonunits.mpr hle hq
  have hx' : x = (x - (q : F)) + (q : F) := by ring
  rw [hx']
  exact add_mem (ValuationSubring.nonunits_subset h) (h₁.contains_rat q)

/-- If `A₁ ⊄ A₂`, some element of the maximal ideal of `A₁` lies outside `A₂`. -/
theorem exists_mem_nonunits_not_mem {A₁ A₂ : ValuationSubring F} (h₁ : IsRationalPlace F A₁)
    (h₂ : IsRationalPlace F A₂) (hne : ¬ A₁ ≤ A₂) : ∃ u : F, u ∈ A₁.nonunits ∧ u ∉ A₂ := by
  obtain ⟨x, hx1, hx2⟩ := IsConcreteLE.not_le_iff_exists.mp hne
  obtain ⟨q, hq⟩ := h₁.residue_rat x hx1
  refine ⟨x - (q : F), hq, fun h => hx2 ?_⟩
  have hx' : x = (x - (q : F)) + (q : F) := by ring
  rw [hx']
  exact add_mem h (h₂.contains_rat q)

variable {A : ValuationSubring F} {W : ValuationSubring (Omega F)}

theorem algebraMap_mem_iff (hW : W.comap (algebraMap F (Omega F)) = A) (x : F) :
    algebraMap F (Omega F) x ∈ W ↔ x ∈ A := by
  rw [← hW, ValuationSubring.mem_comap]

theorem algebraMap_mem_nonunits_iff (hW : W.comap (algebraMap F (Omega F)) = A) (x : F) :
    algebraMap F (Omega F) x ∈ W.nonunits ↔ x ∈ A.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀,
    algebraMap_mem_iff hW, map_eq_zero_iff _ (algebraMap F (Omega F)).injective]

theorem two_ne_zero_omega [CharZero F] : (2 : Omega F) ≠ 0 :=
  two_ne_zero

theorem two_inv_mem [CharZero F] (hA : IsRationalPlace F A) (hW : W.comap (algebraMap F (Omega F)) = A) :
    (2 : Omega F)⁻¹ ∈ W := by
  have h := (algebraMap_mem_iff hW _).mpr (hA.contains_rat (2⁻¹ : ℚ))
  simp only [Rat.cast_inv, Rat.cast_ofNat, map_inv₀] at h
  rwa [map_ofNat] at h

end Places

/-! ### A square root of `-1` and a Galois element negating it -/

section SqrtNegOne

variable (F : Type*) [Field F] [CharZero F]

theorem irreducible_X_sq_add_one : Irreducible (X ^ 2 + C (1 : ℚ)) := by
  have hm : (X ^ 2 + C (1 : ℚ)).Monic := monic_X_pow_add_C (1 : ℚ) (by norm_num : (2 : ℕ) ≠ 0)
  have hdeg : (X ^ 2 + C (1 : ℚ)).natDegree = 2 := natDegree_X_pow_add_C
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [hdeg]) (by rw [hdeg]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun q hq => ?_
  rw [mem_roots hm.ne_zero, IsRoot, eval_add, eval_pow, eval_X, eval_C] at hq
  nlinarith [sq_nonneg q]

/-- There is `i ∈ ℚ̄` with `i² = -1` and `σ₀ ∈ G_ℚ` with `σ₀ i = -i`. -/
theorem exists_sqrt_neg_one_and_conj :
    ∃ (β : Qbar F) (σ : GalQ F), β ^ 2 = -1 ∧ σ β = -β := by
  have : IsAlgClosed (Qbar F) := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Qbar F) (by norm_num : 0 < 2)
  have hmon : (X ^ 2 + C (1 : ℚ)).Monic := monic_X_pow_add_C (1 : ℚ) (by norm_num : (2 : ℕ) ≠ 0)
  have h1 : X ^ 2 + C (1 : ℚ) = minpoly ℚ β :=
    minpoly.eq_of_irreducible_of_monic (irreducible_X_sq_add_one) (by simp [hβ]) hmon
  have h2 : X ^ 2 + C (1 : ℚ) = minpoly ℚ (-β) :=
    minpoly.eq_of_irreducible_of_monic (irreducible_X_sq_add_one) (by simp [hβ]) hmon
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (Qbar F)).mp (h2.symm.trans h1)
  exact ⟨β, σ, hβ, hσ⟩

end SqrtNegOne

/-! ### The main argument -/

section Main

variable {F : Type*} [Field F] [CharZero F]

/-- Under a section, every `s σ` fixes a square root `r` of `f ∈ F` that is congruent to `±1` at a
valuation ring `W` stabilized by all `s σ` (and on which `2` is a unit). -/
theorem section_fixes_root {s : GalQ F →* GalF F} {W : ValuationSubring (Omega F)}
    (hst : ∀ σ : GalQ F, s σ ∈ ValuationSubring.decompositionSubgroup F W)
    (h2 : (2 : Omega F)⁻¹ ∈ W) {f : F} {r : Omega F} (hr : r ^ 2 = algebraMap F (Omega F) f)
    (hrW : r ∈ W) (hsq : r ^ 2 - 1 ^ 2 ∈ W.nonunits) (σ : GalQ F) : s σ r = r := by
  set g := s σ with hgdef
  have hg2 : (g r) ^ 2 = r ^ 2 := by
    rw [← map_pow, hr, AlgEquiv.commutes]
  have hcases : (g r - r) * (g r + r) = 0 := by
    rw [show (g r - r) * (g r + r) = (g r) ^ 2 - r ^ 2 by ring, hg2, sub_self]
  rcases mul_eq_zero.mp hcases with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have hgr : g r = -r := eq_neg_of_add_eq_zero_left h
    refine false_of_swap (hst σ) hrW W.one_mem ?_ hsq ?_ ?_
    · rw [mul_one]
      exact not_mem_nonunits_of_inv_mem W two_ne_zero_omega h2
    · rw [map_sub, map_one, hgr, show -r - 1 = -(r + 1) by ring, neg_mem_iff]
    · rw [map_add, map_one, hgr, show -r + 1 = -(r - 1) by ring, neg_mem_iff]

/-- The core contradiction: no two distinct rational places are both centres. -/
theorem false_of_two_centres {s : GalQ F →* GalF F} (hs : IsSection F s)
    {A₁ A₂ : ValuationSubring F} (hA₁ : IsRationalPlace F A₁) (hA₂ : IsRationalPlace F A₂)
    {W₁ W₂ : ValuationSubring (Omega F)}
    (hW₁ : W₁.comap (algebraMap F (Omega F)) = A₁) (hW₂ : W₂.comap (algebraMap F (Omega F)) = A₂)
    (hst₁ : ∀ σ : GalQ F, s σ ∈ ValuationSubring.decompositionSubgroup F W₁)
    (hst₂ : ∀ σ : GalQ F, s σ ∈ ValuationSubring.decompositionSubgroup F W₂)
    {u : F} (hu₁ : u ∈ A₁.nonunits) (hu₂ : u ∉ A₂) : False := by
  set U := algebraMap F (Omega F) u with hUdef
  have hU₁ : U ∈ W₁.nonunits := (algebraMap_mem_nonunits_iff hW₁ u).mpr hu₁
  have hU₂ : U ∉ W₂ := fun h => hu₂ ((algebraMap_mem_iff hW₂ u).mp h)
  have hU0 : U ≠ 0 := fun h => hU₂ (h ▸ W₂.zero_mem)
  have hV₂ : U⁻¹ ∈ W₂.nonunits := (W₂.inv_mem_nonunits_iff).mpr (Or.inr hU₂)
  obtain ⟨h1U, h1Uinv⟩ := one_add_unit W₁ hU₁
  obtain ⟨h1V, h1Vinv⟩ := one_add_unit W₂ hV₂
  -- the element `f = (1 - u)/(1 + u)` and a square root `r` of it in `Ω`
  set fF : F := (1 - u) / (1 + u) with hfFdef
  have hf : algebraMap F (Omega F) fF = (1 - U) / (1 + U) := by
    simp [fF, U, map_div₀]
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (Omega F) fF)
    (by norm_num : 0 < 2)
  -- at `W₁`: `f ≡ 1`
  have hf₁ : r ^ 2 - 1 ^ 2 ∈ W₁.nonunits := by
    have he : r ^ 2 - 1 ^ 2 = (-2 * (1 + U)⁻¹) * U := by
      rw [hr, hf]
      field_simp
      ring
    rw [he]
    refine mul_mem_nonunits W₁ ?_ hU₁
    exact mul_mem (neg_mem (two_mem W₁)) h1Uinv
  have hrW₁ : r ∈ W₁ := by
    refine mem_of_sq_mem W₁ ?_
    have h := add_mem (ValuationSubring.nonunits_subset hf₁) W₁.one_mem
    rwa [one_pow, sub_add_cancel] at h
  -- at `W₂`: `f ≡ -1`
  have hf₂ : r ^ 2 + 1 ∈ W₂.nonunits := by
    have he : r ^ 2 + 1 = (2 * (1 + U⁻¹)⁻¹) * U⁻¹ := by
      rw [hr, hf]
      have h1V' : U + 1 ≠ 0 := by
        intro h
        apply h1V
        rw [show 1 + U⁻¹ = (U + 1) / U by field_simp, h, zero_div]
      field_simp
      ring
    rw [he]
    refine mul_mem_nonunits W₂ ?_ hV₂
    exact mul_mem (two_mem W₂) h1Vinv
  have hrW₂ : r ∈ W₂ := by
    refine mem_of_sq_mem W₂ ?_
    have h := sub_mem (ValuationSubring.nonunits_subset hf₂) W₂.one_mem
    rwa [add_sub_cancel_right] at h
  -- every `s σ` fixes `r`
  have hfix : ∀ σ : GalQ F, s σ r = r :=
    section_fixes_root hst₁ (two_inv_mem hA₁ hW₁) hr hrW₁ hf₁
  -- the Galois element negating `i`
  obtain ⟨β, σ₀, hβ, hσ₀⟩ := exists_sqrt_neg_one_and_conj F
  set α : Omega F := (β : Omega F) with hαdef
  have hα : α ^ 2 = -1 := by
    have h := congrArg (fun x : Qbar F => (x : Omega F)) hβ
    simpa using h
  have hα0 : α ≠ 0 := by
    intro h
    rw [h] at hα
    norm_num at hα
  have hαinv : α⁻¹ = -α := by
    have h : α * (-α) = 1 := by linear_combination -hα
    exact inv_eq_of_mul_eq_one_right h
  have hαW : α ∈ W₂ := by
    rcases W₂.mem_or_inv_mem α with h | h
    · exact h
    · rw [hαinv] at h
      exact neg_mem_iff.mp h
  have hsα : s σ₀ α = -α := by
    rw [hαdef, hs σ₀ β, hσ₀]
    rfl
  refine false_of_swap (hst₂ σ₀) hrW₂ hαW ?_ ?_ ?_ ?_
  · refine not_mem_nonunits_of_inv_mem W₂ (mul_ne_zero two_ne_zero_omega hα0) ?_
    rw [mul_inv, hαinv]
    exact mul_mem (two_inv_mem hA₂ hW₂) (neg_mem hαW)
  · rwa [hα, sub_neg_eq_add]
  · rw [map_sub, hfix σ₀, hsα, sub_neg_eq_add]
  · rw [map_add, hfix σ₀, hsα, ← sub_eq_add_neg]

end Main

/-! ### Theorem 1 -/

/-- **Theorem 1, uniqueness of the centre** (paper, §1 and the last paragraph of §9.2).
For any section `s` of (1) there is at most one rational point `P` such that `s(G_ℚ)` stabilizes
some extension to `Ω` of the valuation of `P`. (Here `F` is any field of characteristic zero and `s`
any group-homomorphism section; continuity is not needed.) -/
theorem theorem1_centre_unique_proved (F : Type*) [Field F] [CharZero F]
    (s : GalQ F →* GalF F) (hs : IsSection F s)
    (A₁ A₂ : ValuationSubring F) (h₁ : IsCentre F s A₁) (h₂ : IsCentre F s A₂) :
    A₁ = A₂ := by
  obtain ⟨hA₁, W₁, hW₁, hst₁⟩ := h₁
  obtain ⟨hA₂, W₂, hW₂, hst₂⟩ := h₂
  by_contra hne
  have hle : ¬ A₁ ≤ A₂ := fun h => hne (isRationalPlace_eq_of_le hA₁ hA₂ h)
  obtain ⟨u, hu₁, hu₂⟩ := exists_mem_nonunits_not_mem hA₁ hA₂ hle
  exact false_of_two_centres hs hA₁ hA₂ hW₁ hW₂ hst₁ hst₂ hu₁ hu₂

/-- **Theorem 1 reduces to its existence half**: with `theorem1_centre_unique`, the existence of a
centre gives Theorem 1. -/
theorem theorem1_of_existence_proved (h : Theorem1Existence) : Theorem1 := by
  intro F _ _ hF s hc hs
  obtain ⟨A, hA⟩ := h F hF s hc hs
  exact ⟨A, hA, fun B hB => theorem1_centre_unique_proved F s hs B A hB hA⟩

end BirationalSectionQ
