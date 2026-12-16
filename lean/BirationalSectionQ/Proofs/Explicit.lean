-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BirationalSectionQ.Defs.Core
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

/-!
# Proofs of the explicit computations of §3

Proofs of the §3 statements of `Paper/Statements.lean` (`sec3_2_*`, `sec3_3_*`, `sec3_4_*`). Each
theorem `X_proved` has the same statement as `X`. The identities are exact polynomial identities
modulo the quadratic relations; the multipliers in `linear_combination` were found by reducing
`LHS - RHS` modulo the relations with sympy. The point counts over `ZMod 5` and `ZMod 7` use `decide`.
-/

public section

namespace BirationalSectionQ

section Helpers

variable {k : Type*} [Field k]

/-- Binomial coordinates of an explicit sextic. -/
private lemma binCoord_vec (c0 c1 c2 c3 c4 c5 c6 : k) :
    binCoord ![c0, c1, c2, c3, c4, c5, c6] =
      ![c0, c1 / 6, c2 / 15, c3 / 20, c4 / 15, c5 / 6, c6] := by
  have h1 : Nat.choose 6 1 = 6 := rfl
  have h2 : Nat.choose 6 2 = 15 := rfl
  have h3 : Nat.choose 6 3 = 20 := rfl
  have h4 : Nat.choose 6 4 = 15 := rfl
  funext i
  fin_cases i <;> simp [binCoord, h1, h2, h3, h4]

omit [Field k] in
/-- Reversal of an explicit vector of length 7. -/
private lemma revCoord_vec (a0 a1 a2 a3 a4 a5 a6 : k) :
    revCoord ![a0, a1, a2, a3, a4, a5, a6] = ![a6, a5, a4, a3, a2, a1, a0] := by
  funext i
  fin_cases i <;> rfl

private lemma sexticU_vec (c0 c1 c2 c3 c4 c5 c6 : k) :
    sexticU ![c0, c1, c2, c3, c4, c5, c6] =
      2 * c0 * c6 - 12 * (c1 / 6) * (c5 / 6) + 30 * (c2 / 15) * (c4 / 15) - 20 * (c3 / 20) ^ 2 := by
  rw [sexticU, binCoord_vec]
  rfl

private lemma sexticR_vec (c0 c1 c2 c3 c4 c5 c6 : k) :
    sexticR ![c0, c1, c2, c3, c4, c5, c6] =
      ![2 * (c0 * (c4 / 15) - 4 * (c1 / 6) * (c3 / 20) + 3 * (c2 / 15) ^ 2),
        c0 * (c5 / 6) - 3 * (c1 / 6) * (c4 / 15) + 2 * (c2 / 15) * (c3 / 20),
        (c0 * c6 - 9 * (c2 / 15) * (c4 / 15) + 8 * (c3 / 20) ^ 2) / 3,
        c6 * (c1 / 6) - 3 * (c5 / 6) * (c2 / 15) + 2 * (c4 / 15) * (c3 / 20),
        2 * (c6 * (c2 / 15) - 4 * (c5 / 6) * (c3 / 20) + 3 * (c4 / 15) ^ 2)] := by
  rw [sexticR, binCoord_vec, revCoord_vec]
  rfl

private lemma quartI_vec (x0 x1 x2 x3 x4 : k) :
    quartI ![x0, x1, x2, x3, x4] = x0 * x4 - 4 * x1 * x3 + 3 * x2 ^ 2 := rfl

private lemma quartJ_vec (x0 x1 x2 x3 x4 : k) :
    quartJ ![x0, x1, x2, x3, x4] =
      x0 * x2 * x4 + 2 * x1 * x2 * x3 - x2 ^ 3 - x0 * x3 ^ 2 - x4 * x1 ^ 2 := rfl

private lemma smul_vec5 (c x0 x1 x2 x3 x4 : k) :
    c • (![x0, x1, x2, x3, x4] : Fin 5 → k) = ![c * x0, c * x1, c * x2, c * x3, c * x4] := by
  funext i
  fin_cases i <;> rfl

omit [Field k] in
private lemma vec5_congr {x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : k} (h0 : x0 = y0) (h1 : x1 = y1)
    (h2 : x2 = y2) (h3 : x3 = y3) (h4 : x4 = y4) :
    (![x0, x1, x2, x3, x4] : Fin 5 → k) = ![y0, y1, y2, y3, y4] := by
  subst h0 h1 h2 h3 h4
  rfl

end Helpers

/-! ### §3.2 -/

theorem sec3_2_interpolation_proved {k : Type*} [Field k] [CharZero k] (u : k) (ha : interpA u ≠ 0) :
    interpZ u ^ 2 - 2 * interpY u ^ 2 = interpT u ^ 2 + 16 ∧
      -6 * interpJ u = 2 * (interpT u ^ 2 + 16) / 9 ∧
        -2 * (27 * interpJ u + 16) = 2 * interpT u ^ 2 := by
  have ht : 2 * interpA u * interpT u = 16 + 2 * interpY u ^ 2 - interpA u ^ 2 := by
    rw [interpT]
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [interpZ]
    linear_combination ht
  · rw [interpJ]
    ring
  · rw [interpJ]
    ring

theorem sec3_2_values_at_zero_proved {k : Type*} [Field k] [CharZero k] :
    interpA (0 : k) = 4 ∧ interpY (0 : k) = 0 ∧ interpT (0 : k) = 0 ∧ interpZ (0 : k) = 4 ∧
      interpJ (0 : k) = -16 / 27 := by
  norm_num [interpA, interpY, interpT, interpZ, interpJ]

theorem sec3_2_values_at_b_proved {k : Type*} [Field k] [CharZero k] (b : k) (hb : b ^ 2 = -19) :
    interpA b = -b / 2 ∧ interpY b = 9 / 4 ∧ interpT b = 13 * b / 8 ∧ interpZ b = 9 * b / 8 ∧
      interpJ b = 81 / 64 ∧ (13 * b / 8) ^ 2 + 16 = -2187 / 64 ∧
        (9 * b / 8) ^ 2 - 2 * (9 / 4) ^ 2 = -2187 / 64 := by
  have hb0 : b ≠ 0 := by
    rintro rfl
    norm_num at hb
  have hA : interpA b = -b / 2 := by
    rw [interpA]
    linear_combination (4 / 19 : k) * hb
  have hY : interpY b = 9 / 4 := by
    rw [interpY]
    linear_combination (-9 / 76 : k) * hb
  have hne : 2 * (-b / 2) ≠ 0 := by
    intro h
    apply hb0
    linear_combination -h
  have hT : interpT b = 13 * b / 8 := by
    rw [interpT, hA, hY, div_eq_iff hne]
    linear_combination (11 / 8 : k) * hb
  have hZ : interpZ b = 9 * b / 8 := by
    rw [interpZ, hA, hT]
    ring
  have hJ : interpJ b = 81 / 64 := by
    rw [interpJ, hT]
    linear_combination (-169 / 1728 : k) * hb
  refine ⟨hA, hY, hT, hZ, hJ, ?_, ?_⟩
  · linear_combination (169 / 64 : k) * hb
  · linear_combination (81 / 64 : k) * hb

/-! ### §3.3 -/

theorem sec3_3_cubic_invariants_proved {k : Type*} [Field k] [CharZero k] (r b : k) (hr : r ^ 2 = 2)
    (hb : b ^ 2 = -19) :
    cubicDisc (1 + r) (-3 * (7 - 3 * r)) (-3 * (7 + 3 * r)) (1 - r) = 2 ^ 14 * 3 ^ 3 ∧
      cubicJ (1 + r) (-3 * (7 - 3 * r)) (-3 * (7 + 3 * r)) (1 - r) = 1728 * (1399 - 988 * r) ∧
      cubicJ (1 - r) (-3 * (7 + 3 * r)) (-3 * (7 - 3 * r)) (1 + r) = 1728 * (1399 + 988 * r) ∧
      cubicDisc 2 (-3 * (1 + 9 * b)) (-3 * (1 - 9 * b)) 2 = 13824 ^ 2 ∧
      cubicJ 2 (-3 * (1 + 9 * b)) (-3 * (1 - 9 * b)) 2 = -96 ^ 3 ∧
      cubicJ 2 (-3 * (1 - 9 * b)) (-3 * (1 + 9 * b)) 2 = -96 ^ 3 := by
  have hp : (1 + r) ≠ 0 := by
    intro h
    have h1 : (1 : k) = 0 := by linear_combination (r - 1) * h - hr
    exact one_ne_zero h1
  have hm : (1 - r) ≠ 0 := by
    intro h
    have h1 : (1 : k) = 0 := by linear_combination (-1 - r) * h - hr
    exact one_ne_zero h1
  have hD24 : cubicDisc (1 + r) (-3 * (7 - 3 * r)) (-3 * (7 + 3 * r)) (1 - r) = 2 ^ 14 * 3 ^ 3 := by
    rw [cubicDisc]
    linear_combination (13824 * r ^ 2 + 82944) * hr
  have hD24r : cubicDisc (1 - r) (-3 * (7 + 3 * r)) (-3 * (7 - 3 * r)) (1 + r) = 2 ^ 14 * 3 ^ 3 := by
    rw [cubicDisc]
    linear_combination (13824 * r ^ 2 + 82944) * hr
  have hD19 : cubicDisc 2 (-3 * (1 + 9 * b)) (-3 * (1 - 9 * b)) 2 = 13824 ^ 2 := by
    rw [cubicDisc]
    linear_combination (531441 * b ^ 2 - 10058013) * hb
  have hD19r : cubicDisc 2 (-3 * (1 - 9 * b)) (-3 * (1 + 9 * b)) 2 = 13824 ^ 2 := by
    rw [cubicDisc]
    linear_combination (531441 * b ^ 2 - 10058013) * hb
  refine ⟨hD24, ?_, ?_, hD19, ?_, ?_⟩
  · rw [cubicJ, hD24, div_eq_iff (mul_ne_zero (pow_ne_zero 2 hp) (by norm_num))]
    linear_combination (322486272 * r ^ 4 - 2579890176 * r ^ 3 + 12039487488 * r ^ 2
      + 719884910592 * r + 518319046656) * hr
  · rw [cubicJ, hD24r, div_eq_iff (mul_ne_zero (pow_ne_zero 2 hm) (by norm_num))]
    linear_combination (322486272 * r ^ 4 + 2579890176 * r ^ 3 + 12039487488 * r ^ 2
      - 719884910592 * r + 518319046656) * hr
  · rw [cubicJ, hD19, div_eq_iff (by norm_num)]
    linear_combination (99179645184 * b ^ 4 - 1873393297920 * b ^ 2 + 35594880807168) * hb
  · rw [cubicJ, hD19r, div_eq_iff (by norm_num)]
    linear_combination (99179645184 * b ^ 4 - 1873393297920 * b ^ 2 + 35594880807168) * hb

theorem sec3_3_point_counts_proved :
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
  refine ⟨?_, ?_⟩
  · decide
  · decide

/-! ### §3.4 -/

theorem sec3_4_generic_proved {k : Type*} [Field k] [CharZero k] (s v : k)
    (hv : v ^ 2 = 9 * s ^ 2 - 32) :
    sexticU (sexticG s v) = 1152 / 5 * (6 - s ^ 2) ∧
      sexticR (sexticG s v) = (192 / 25 : k) • ![12 + 22 * s + 3 * s ^ 2, v * (s - 3), s ^ 2 - 12,
        v * (-s - 3), 12 - 22 * s + 3 * s ^ 2] := by
  refine ⟨?_, ?_⟩
  · rw [sexticG, sexticU_vec]
    linear_combination (-64 / 5 : k) * hv
  · rw [sexticG, sexticR_vec, smul_vec5]
    refine vec5_congr ?_ ?_ ?_ ?_ ?_
    · linear_combination (8 / 5 : k) * hv
    · ring
    · linear_combination (8 / 75 : k) * hv
    · ring
    · linear_combination (8 / 5 : k) * hv

theorem sec3_4_comparison_at_81_64_proved {k : Type*} [Field k] [CharZero k] (s v b : k)
    (hs : s ^ 2 = -243 / 32) (hv : v ^ 2 = 9 * s ^ 2 - 32) (hb : b ^ 2 = -19) :
    sexticU (sexticG s v) = 3132 ∧ sexticU (sexticGprime b) = 1856 ∧
      (75 / 32 * (16 / 27) : k) • sexticR (sexticG s v) =
        ![-115 + 704 * s / 3, 32 * v * (s - 3) / 3, -209, 32 * v * (-s - 3) / 3, -115 - 704 * s / 3] ∧
      (75 / 32 : k) • sexticR (sexticGprime b) = ![-867 + 27 * b, 0, -430, 0, -867 - 27 * b] ∧
      quartI ((75 / 32 * (16 / 27) : k) • sexticR (sexticG s v)) = 1320240 ∧
      quartJ ((75 / 32 * (16 / 27) : k) • sexticR (sexticG s v)) = -249675200 ∧
      quartI ((75 / 32 : k) • sexticR (sexticGprime b)) = 1320240 ∧
      quartJ ((75 / 32 : k) • sexticR (sexticGprime b)) = -249675200 := by
  have hU : sexticU (sexticG s v) = 3132 := by
    rw [sexticG, sexticU_vec]
    linear_combination (-64 / 5 : k) * hv + (-1152 / 5 : k) * hs
  have hU' : sexticU (sexticGprime b) = 1856 := by
    rw [sexticGprime, sexticU_vec]
    linear_combination (-486 / 5 : k) * hb
  have hR : (75 / 32 * (16 / 27) : k) • sexticR (sexticG s v) =
      ![-115 + 704 * s / 3, 32 * v * (s - 3) / 3, -209, 32 * v * (-s - 3) / 3,
        -115 - 704 * s / 3] := by
    rw [sexticG, sexticR_vec, smul_vec5]
    refine vec5_congr ?_ ?_ ?_ ?_ ?_
    · linear_combination (20 / 9 : k) * hv + (32 : k) * hs
    · ring
    · linear_combination (4 / 27 : k) * hv + (32 / 3 : k) * hs
    · ring
    · linear_combination (20 / 9 : k) * hv + (32 : k) * hs
  have hR' : (75 / 32 : k) • sexticR (sexticGprime b) = ![-867 + 27 * b, 0, -430, 0, -867 - 27 * b] := by
    rw [sexticGprime, sexticR_vec, smul_vec5]
    refine vec5_congr ?_ ?_ ?_ ?_ ?_
    · linear_combination (729 / 16 : k) * hb
    · ring
    · linear_combination (729 / 32 : k) * hb
    · ring
    · linear_combination (729 / 16 : k) * hb
  refine ⟨hU, hU', hR, hR', ?_, ?_, ?_, ?_⟩
  · rw [hR, quartI_vec]
    linear_combination (4096 * s ^ 2 / 9 - 4096 : k) * hv + (4096 * s ^ 2 - 137600 : k) * hs
  · rw [hR, quartJ_vec]
    linear_combination (-2220032 * s ^ 2 / 9 - 192512 : k) * hv
      + (34528512 - 2220032 * s ^ 2 : k) * hs
  · rw [hR', quartI_vec]
    linear_combination (-729 : k) * hb
  · rw [hR', quartJ_vec]
    linear_combination (313470 : k) * hb

theorem sec3_4_generator_check_proved {k : Type*} [Field k] [CharZero k] (a₃ : k) (h : a₃ ^ 2 = 1 / 10) :
    sexticU ![1, 0, 0, 20 * a₃, 0, 0, 1] = 0 ∧
      sexticR ![1, 0, 0, 20 * a₃, 0, 0, 1] = ![0, 0, 3 / 5, 0, 0] ∧
      quartI (sexticR ![1, 0, 0, 20 * a₃, 0, 0, 1]) ≠ 0 ∧
      quartJ (sexticR ![1, 0, 0, 20 * a₃, 0, 0, 1]) ≠ 0 := by
  have hR : sexticR ![1, 0, 0, 20 * a₃, 0, 0, 1] = ![0, 0, 3 / 5, 0, 0] := by
    rw [sexticR_vec]
    refine vec5_congr ?_ ?_ ?_ ?_ ?_
    · ring
    · ring
    · linear_combination (8 / 3 : k) * h
    · ring
    · ring
  refine ⟨?_, hR, ?_, ?_⟩
  · rw [sexticU_vec]
    linear_combination (-20 : k) * h
  · rw [hR, quartI_vec]
    norm_num
  · rw [hR, quartJ_vec]
    norm_num

end BirationalSectionQ
