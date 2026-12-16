-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BirationalSectionQ.Defs.Core
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-!
# §§4.2, 5.2: the auxiliary prime, the substitution, and `√2 ∈ ℚ_7`

Proofs of the four statements `sec4_2_auxiliary_primes`, `sec4_2_substitution_finite`,
`sec4_2_substitution_fixes` and `sec5_2_two_square_in_Q7` of `Paper/Statements.lean`
(here with the suffix `_proved`).

* Auxiliary primes: every prime `q ≡ 97 (mod 456)` works (Dirichlet). For such `q`, `-1`, `2` and
  `3` are squares mod `q` (`q ≡ 1 mod 8`, `q ≡ 1 mod 3` with reciprocity), so `-6` is; and `-19` is
  not, since otherwise `19` would be a square mod `q`, hence `q ≡ 2` a square mod `19`.
* Finite branch: a root of `x² + 19` in `ℚ_q` is integral and reduces to a square root of `-19`
  mod `q`; the constant `c` is a rational approximation of `-x/(x² + 19)`.
* `√2 ∈ ℚ_7`: Hensel's lemma for `X² - 2` at `3`.
-/

public section

namespace BirationalSectionQ

open Polynomial

/-! ### §4.2, the auxiliary prime -/

/-- `97` is a unit modulo `456 = 8 · 3 · 19` (its inverse is `409`). -/
private lemma isUnit_97_mod_456 : IsUnit (97 : ZMod 456) :=
  isUnit_iff_exists_inv.2 ⟨409, by decide⟩

/-- A natural number `q` with `(q : ZMod 456) = 97` satisfies `q % 456 = 97`. -/
private lemma mod_456_of_cast {q : ℕ} (h : (q : ZMod 456) = 97) : q % 456 = 97 := by
  have h1 := congrArg ZMod.val h
  rw [ZMod.val_natCast] at h1
  rw [h1]
  rfl

/-- The residue of `q` in `ZMod m` from `q % m`. -/
private lemma natCast_zmod_of_mod {q m r : ℕ} (h : q % m = r) : (q : ZMod m) = (r : ZMod m) := by
  rw [← ZMod.natCast_mod, h]

/-- `2` is not a square modulo `19`. -/
private lemma not_isSquare_two_mod_19 : ¬ IsSquare (2 : ZMod 19) := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  rw [ZMod.exists_sq_eq_two_iff (p := 19) (by norm_num)]
  norm_num

/-- For a prime `q ≡ 97 (mod 456)`, `-6` is a square and `-19` is not a square modulo `q`. -/
private lemma squares_of_mod_456 {q : ℕ} [Fact q.Prime] (hq : q % 456 = 97) :
    IsSquare ((-6 : ℤ) : ZMod q) ∧ ¬ IsSquare ((-19 : ℤ) : ZMod q) := by
  have h8 : q % 8 = 1 := by omega
  have h4 : q % 4 = 1 := by omega
  have h3 : q % 3 = 1 := by omega
  have h19 : q % 19 = 2 := by omega
  have hq2 : q ≠ 2 := by omega
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have hneg1 : IsSquare (-1 : ZMod q) := ZMod.exists_sq_eq_neg_one_iff.2 (by omega)
  have htwo : IsSquare (2 : ZMod q) := (ZMod.exists_sq_eq_two_iff hq2).2 (Or.inl h8)
  have hthree : IsSquare ((3 : ℕ) : ZMod q) := by
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := q) (q := 3) h4 (by norm_num),
      natCast_zmod_of_mod h3, Nat.cast_one]
    exact ⟨1, (mul_one 1).symm⟩
  refine ⟨?_, fun hsq => ?_⟩
  · have hsix : ((-6 : ℤ) : ZMod q) = (-1) * 2 * ((3 : ℕ) : ZMod q) := by push_cast; ring
    rw [hsix]
    exact (hneg1.mul htwo).mul hthree
  · have h19sq : IsSquare ((19 : ℕ) : ZMod q) := by
      have hnine : ((19 : ℕ) : ZMod q) = (-1) * ((-19 : ℤ) : ZMod q) := by push_cast; ring
      rw [hnine]
      exact hneg1.mul hsq
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := q) (q := 19) h4 (by norm_num),
      natCast_zmod_of_mod h19, Nat.cast_ofNat] at h19sq
    exact not_isSquare_two_mod_19 h19sq

theorem sec4_2_auxiliary_primes_proved (N : ℕ) :
    ∃ q > N, q.Prime ∧ IsSquare ((-6 : ℤ) : ZMod q) ∧ ¬ IsSquare ((-19 : ℤ) : ZMod q) := by
  obtain ⟨q, hqN, hq, hmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod isUnit_97_mod_456 N
  have : Fact q.Prime := ⟨hq⟩
  exact ⟨q, hqN, hq, squares_of_mod_456 (mod_456_of_cast hmod)⟩

/-! ### §4.2, formula (4) -/

/-- If `-19` is not a square modulo `q`, then `x² + 19 ≠ 0` for every `x ∈ ℚ_q`. -/
private lemma sq_add_nineteen_ne_zero (q : ℕ) [Fact q.Prime]
    (hq : ¬ IsSquare ((-19 : ℤ) : ZMod q)) (x : ℚ_[q]) : x ^ 2 + 19 ≠ 0 := by
  intro h
  have hx2 : x ^ 2 = ((-19 : ℤ) : ℚ_[q]) := by push_cast; linear_combination h
  have hxle : ‖x‖ ≤ 1 := by
    have hn : ‖x‖ ^ 2 ≤ 1 := by
      rw [← norm_pow, hx2]
      exact Padic.norm_int_le_one _
    exact (pow_le_one_iff_of_nonneg (norm_nonneg x) (by norm_num)).1 hn
  set y : ℤ_[q] := ⟨x, hxle⟩ with hy_def
  have hy : y ^ 2 + 19 = 0 := by
    apply PadicInt.ext
    push_cast
    exact h
  apply hq
  refine ⟨PadicInt.toZMod y, ?_⟩
  have hz := congrArg PadicInt.toZMod hy
  simp only [map_add, map_pow, map_ofNat, map_zero] at hz
  push_cast
  linear_combination -hz

theorem sec4_2_substitution_finite_proved (q : ℕ) [Fact q.Prime]
    (hq : ¬ IsSquare ((-19 : ℤ) : ZMod q)) (x : ℚ_[q]) :
    x ^ 2 + 19 ≠ 0 ∧ ∃ c : ℚ, ‖x + (c : ℚ_[q]) * (x ^ 2 + 19)‖ < 1 := by
  have hs := sq_add_nineteen_ne_zero q hq x
  refine ⟨hs, ?_⟩
  have hspos : 0 < ‖x ^ 2 + 19‖ := norm_pos_iff.2 hs
  obtain ⟨r, hr⟩ := Padic.rat_dense q (-x / (x ^ 2 + 19)) (one_div_pos.2 hspos)
  refine ⟨r, ?_⟩
  have hid : x + (r : ℚ_[q]) * (x ^ 2 + 19) =
      -((-x / (x ^ 2 + 19) - r) * (x ^ 2 + 19)) := by
    field_simp
    ring
  rw [hid, norm_neg, norm_mul]
  exact (lt_div_iff₀ hspos).1 (by simpa using hr)

theorem sec4_2_substitution_fixes_proved {k : Type*} [Field k] (b c : k) (hb : b ^ 2 = -19) :
    b + c * (b ^ 2 + 19) = b ∧ -b + c * ((-b) ^ 2 + 19) = -b ∧
      b / (1 + b ^ 2 + 19) = b ∧ -b / (1 + (-b) ^ 2 + 19) = -b := by
  have h0 : b ^ 2 + 19 = 0 := by rw [hb]; ring
  have h0' : (-b) ^ 2 + 19 = 0 := by rw [neg_sq, h0]
  have h1 : 1 + b ^ 2 + 19 = 1 := by rw [add_assoc, h0, add_zero]
  have h1' : 1 + (-b) ^ 2 + 19 = 1 := by rw [add_assoc, h0', add_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0, mul_zero, add_zero]
  · rw [h0', mul_zero, add_zero]
  · rw [h1, div_one]
  · rw [h1', div_one]

/-! ### §5.2, `2` is a square in `ℚ_7` -/

theorem sec5_2_two_square_in_Q7_proved : ∃ r : ℚ_[7], r ^ 2 = 2 := by
  have hval : aeval (3 : ℤ_[7]) (X ^ 2 - 2 : ℤ[X]) = ((7 : ℤ) : ℤ_[7]) := by
    simp only [map_sub, map_pow, aeval_X, map_ofNat]
    push_cast
    norm_num
  have hder : aeval (3 : ℤ_[7]) (derivative (X ^ 2 - 2 : ℤ[X])) = ((6 : ℤ) : ℤ_[7]) := by
    simp [aeval_def]
  have hlt : ‖((7 : ℤ) : ℤ_[7])‖ < 1 := (PadicInt.norm_int_lt_one_iff_dvd 7).2 (by norm_num)
  have hsix : ‖((6 : ℤ) : ℤ_[7])‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h => ?_)
    have := (PadicInt.norm_int_lt_one_iff_dvd 6).1 h
    norm_num at this
  have hnorm : ‖aeval (3 : ℤ_[7]) (X ^ 2 - 2 : ℤ[X])‖ <
      ‖aeval (3 : ℤ_[7]) (derivative (X ^ 2 - 2 : ℤ[X]))‖ ^ 2 := by
    rw [hval, hder, hsix, one_pow]
    exact hlt
  obtain ⟨z, hz, -⟩ := hensels_lemma hnorm
  have hz2 : z ^ 2 = 2 := by
    simp only [map_sub, map_pow, aeval_X, map_ofNat] at hz
    linear_combination hz
  refine ⟨(z : ℚ_[7]), ?_⟩
  rw [← PadicInt.coe_pow, hz2]
  rfl

end BirationalSectionQ
