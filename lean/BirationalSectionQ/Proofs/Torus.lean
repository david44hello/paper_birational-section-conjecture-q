-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BirationalSectionQ.Defs.Core
public import BirationalSectionQ.Proofs.TorusDescent
public import Mathlib.NumberTheory.NumberField.Units.Basic
public import Mathlib.Topology.Algebra.Field
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

public section
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum
open scoped WithZero Topology

/-!
# Units for the imaginary quadratic parameter

There are no real embeddings. At the sole infinite place the product formula
forces every unit to have absolute value one, and hence to be torsion.
-/

open NumberField NumberField.InfinitePlace
namespace BirationalSectionQ.PowerDescent

variable {K : Type*} [Field K] [NumberField K]

theorem finite_units (b : K) (hb : b ^ 2 = -19)
    (hd : Module.finrank ℚ K = 2) : Finite (𝓞 K)ˣ := by
  classical
  have hreal : nrRealPlaces K = 0 := by
    refine Fintype.card_eq_zero_iff.mpr ⟨fun ⟨_, hw⟩ => ?_⟩
    let f := embedding_of_isReal hw
    have h := sq_nonneg (f b)
    rw [← map_pow, hb, map_neg, map_ofNat] at h
    norm_num at h
  have hcard := card_add_two_mul_card_eq_rank K
  have hnum := card_eq_nrRealPlaces_add_nrComplexPlaces K
  have : Subsingleton (InfinitePlace K) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  apply Finite.of_surjective (fun x : NumberField.Units.torsion K => x.val)
  intro x
  refine ⟨⟨x, (NumberField.Units.mem_torsion K).mpr ?_⟩, rfl⟩
  intro w
  have h := NumberField.Units.sum_mult_mul_log x
  rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ w)
    (fun v _ hv => (hv (Subsingleton.elim _ _)).elim)] at h
  exact Real.eq_one_of_pos_of_log_eq_zero (NumberField.Units.pos_at_place x w)
    ((mul_eq_zero.mp h).resolve_left mult_coe_ne_zero)

end BirationalSectionQ.PowerDescent

/-!
## Rationality at a place above three

A rational approximation to a square root of -19 at such a place would force
both the numerator and denominator of a reduced rational number to be divisible
by three. The inverse image of the closure of the rationals is consequently a
proper intermediate field of the quadratic field.
-/

namespace BirationalSectionQ.PowerDescent

variable {K : Type*} [Field K] [NumberField K]

theorem reduced_obstruction (r : ℚ) :
    ¬ (3 : ℤ) ∣ r.num ^ 2 + 19 * (r.den : ℤ) ^ 2 := by
  intro h
  have hr := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h
  push_cast at hr
  have both : ∀ n d : ZMod 3, n ^ 2 + 19 * d ^ 2 = 0 → n = 0 ∧ d = 0 := by decide
  obtain ⟨hn, hd⟩ := both _ _ hr
  have hn' : 3 ∣ r.num.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hn)
  have hd' : 3 ∣ r.den := (ZMod.natCast_eq_zero_iff _ 3).mp hd
  have ht := Nat.dvd_gcd hn' hd'
  rw [r.reduced] at ht
  exact (by decide : ¬3 ∣ (1 : ℕ)) ht

theorem place_over_three (K : Type*) [Field K] [NumberField K] :
    ∃ v : HeightOneSpectrum (𝓞 K), v.asIdeal.LiesOver (Ideal.span {(3 : ℤ)}) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : (Ideal.span {(3 : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime 3
  obtain ⟨P, hP, hP3⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 K) (Ideal.span {(3 : ℤ)})
  have hne : P ≠ ⊥ := by
    have h := (Ideal.mem_of_liesOver P (Ideal.span {(3 : ℤ)}) 3).mp
      (Ideal.subset_span (Set.mem_singleton _))
    intro hbot
    rw [hbot, Ideal.mem_bot] at h
    norm_num at h
  exact ⟨⟨P, hP.isPrime, hne⟩, hP3⟩

theorem no_small_square (v : HeightOneSpectrum (𝓞 K))
    [v.asIdeal.LiesOver (Ideal.span {(3 : ℤ)})] (r : ℚ) :
    ¬v.valuation K ((r : K) ^ 2 + 19) < 1 := by
  intro h
  have hd : v.valuation K (r.den : K) ≤ 1 := by
    simpa using v.valuation_le_one (K := K) (r.den : 𝓞 K)
  let m := r.num ^ 2 + 19 * (r.den : ℤ) ^ 2
  have he : algebraMap (𝓞 K) K (algebraMap ℤ (𝓞 K) m) =
      ((r : K) ^ 2 + 19) * (r.den : K) ^ 2 := by
    have hd0 : (r.den : K) ≠ 0 := by exact_mod_cast r.den_ne_zero
    change algebraMap (𝓞 K) K (m : 𝓞 K) = _
    rw [map_intCast]
    simp only [m, Int.cast_add, Int.cast_pow, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast, Rat.cast_def]
    field_simp
  have hm : algebraMap ℤ (𝓞 K) m ∈ v.asIdeal := by
    apply (v.valuation_lt_one_iff_mem (K := K) _).mp
    change v.valuation K (algebraMap (𝓞 K) K (algebraMap ℤ (𝓞 K) m)) < 1
    rw [he, map_mul, map_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hd)) h
  exact reduced_obstruction r (Ideal.mem_span_singleton.mp
    ((Ideal.mem_of_liesOver v.asIdeal (Ideal.span {(3 : ℤ)}) m).mpr hm))

theorem not_in_closure (b : K) (hb : b ^ 2 = -19)
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver (Ideal.span {(3 : ℤ)})] :
    algebraMap K (v.adicCompletion K) b ∉
      closure (Set.range (algebraMap ℚ (v.adicCompletion K))) := by
  intro h
  let f : v.adicCompletion K → v.adicCompletion K := fun x => x ^ 2 + 19
  have hf : Continuous f := (continuous_id.pow 2).add continuous_const
  have hc := mem_closure_image hf.continuousAt h
  have he : f (algebraMap K (v.adicCompletion K) b) = 0 := by
    simp only [f, ← map_pow, hb, map_neg, map_ofNat, neg_add_cancel]
  rw [he] at hc
  obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hr⟩ := close_point _ _ hc
  apply no_small_square v r
  rw [← valuedAdicCompletion_eq_valuation' v]
  change Valued.v (algebraMap K (v.adicCompletion K) ((r : K) ^ 2 + 19)) < 1
  simpa [f, map_ofNat] using hr

theorem rational_of_local (b : K) (hb : b ^ 2 = -19) (hd : Module.finrank ℚ K = 2)
    (a : K) (h : ∀ v : HeightOneSpectrum (𝓞 K), algebraMap K (v.adicCompletion K) a ∈
      closure (Set.range (algebraMap ℚ (v.adicCompletion K)))) :
    ∃ r : ℚ, algebraMap ℚ K r = a := by
  obtain ⟨v, hv⟩ := place_over_three K
  let S := (algebraMap ℚ (v.adicCompletion K)).fieldRange.topologicalClosure
  let T := S.comap (algebraMap K (v.adicCompletion K))
  let E : IntermediateField ℚ K := T.toIntermediateField fun r => SubfieldClass.ratCast_mem T r
  have hne : E ≠ ⊤ := by
    intro htop
    have hm : b ∈ E := htop.symm ▸ IntermediateField.mem_top
    exact not_in_closure b hb v hm
  have hs := IntermediateField.isSimpleOrder_of_finrank_prime ℚ K (hd.symm ▸ Nat.prime_two)
  have hbot := (hs.eq_bot_or_eq_top E).resolve_right hne
  have ha : a ∈ E := h v
  rw [hbot] at ha
  exact ha

end BirationalSectionQ.PowerDescent

namespace BirationalSectionQ
open IsDedekindDomain NumberField PowerDescent

theorem sec9_1_descent_proved {K : Type*} [Field K] [NumberField K] [Finite (𝓞 K)ˣ]
    (z : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ)
    (hfin : {v : HeightOneSpectrum (𝓞 K) | Valued.v ((z v : v.adicCompletion K)) ≠ 1}.Finite)
    (hkum : ∀ n : ℕ, 0 < n → ∃ c : Kˣ, ∀ v : HeightOneSpectrum (𝓞 K),
      ∃ y : (v.adicCompletion K)ˣ,
        (z v : v.adicCompletion K) = algebraMap K (v.adicCompletion K) (c : K) * (y : _) ^ n) :
    ∃ zs : Kˣ, ∀ v : HeightOneSpectrum (𝓞 K),
      (z v : v.adicCompletion K) = algebraMap K (v.adicCompletion K) (zs : K) := by
  have h : ∀ n : ℕ, 0 < n → ∃ a : Kˣ, ∀ v : HeightOneSpectrum (𝓞 K),
      ∃ y : (v.adicCompletion K)ˣ, z v / localization v a = y ^ n := by
    intro n hn
    obtain ⟨a, ha⟩ := hkum n hn
    refine ⟨a, fun v => ?_⟩
    obtain ⟨y, hy⟩ := ha v
    refine ⟨y, div_eq_iff_eq_mul.mpr ?_⟩
    rw [mul_comm]
    exact Units.ext hy
  obtain ⟨zs, hzs⟩ := descent z hfin h
  exact ⟨zs, fun v => congrArg Units.val (hzs v).symm⟩

theorem sec9_1_units_finite_proved {K : Type*} [Field K] [NumberField K] (b : K) (hb : b ^ 2 = -19)
    (hdeg : Module.finrank ℚ K = 2) : Finite (𝓞 K)ˣ := by
  exact finite_units b hb hdeg

theorem sec9_1_local_powers_separated_proved {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : (v.adicCompletion K)ˣ)
    (h : ∀ n : ℕ, 0 < n → ∃ y : (v.adicCompletion K)ˣ, x = y ^ n) : x = 1 := by
  exact local_separation v x h

end BirationalSectionQ

/-!
## From the global torus value to a rational parameter

The value one corresponds to infinity. Otherwise invert the fraction over the
global field, then use the obstruction above three to descend to the rationals.
-/

namespace BirationalSectionQ
open PowerDescent

variable {K : Type*} [Field K] [NumberField K]

theorem zval_ne_zero (b : K) (v : HeightOneSpectrum (𝓞 K))
    (x : OnePoint (v.adicCompletion K))
    (hx : x ≠ ((algebraMap K (v.adicCompletion K) b : v.adicCompletion K) : OnePoint _) ∧
          x ≠ ((algebraMap K (v.adicCompletion K) (-b) : v.adicCompletion K) : OnePoint _)) :
    zval b v x ≠ 0 := by
  let f := algebraMap K (v.adicCompletion K)
  induction x using OnePoint.rec with
  | infty => exact one_ne_zero
  | coe y =>
    have h₁ : y ≠ f b := fun h => hx.1 (congrArg OnePoint.some h)
    have h₂ : y ≠ -(f b) := fun h =>
      hx.2 (congrArg OnePoint.some (h.trans (map_neg f b).symm))
    exact div_ne_zero (sub_ne_zero.mpr h₁) (mt eq_neg_of_add_eq_zero_left h₂)

theorem invert_fraction {F : Type*} [Field F] (b y z : F) (hz : z ≠ 1)
    (hh : y + b ≠ 0) (he : (y - b) / (y + b) = z) :
    y = b * (1 + z) / (1 - z) := by
  rw [div_eq_iff hh] at he
  apply (eq_div_iff (sub_ne_zero.mpr (Ne.symm hz))).mpr
  linear_combination he

theorem invert_local (b a : K) (ha : a ≠ 1) (v : HeightOneSpectrum (𝓞 K))
    (x : OnePoint (v.adicCompletion K)) (hr : IsQpRational v x)
    (hh : x ≠ ((algebraMap K (v.adicCompletion K) (-b) : v.adicCompletion K) : OnePoint _))
    (he : zval b v x = algebraMap K (v.adicCompletion K) a) :
    let y := algebraMap K (v.adicCompletion K) (b * (1 + a) / (1 - a))
    x = (y : OnePoint _) ∧ y ∈ closure (Set.range (algebraMap ℚ (v.adicCompletion K))) := by
  let f := algebraMap K (v.adicCompletion K)
  have hn : f a ≠ 1 := fun h => ha (f.injective (h.trans (map_one f).symm))
  rcases hr with rfl | ⟨y, rfl, hy⟩
  · exact (hn he.symm).elim
  have hs : y + f b ≠ 0 := by
    intro h
    apply hh
    exact congrArg OnePoint.some ((eq_neg_of_add_eq_zero_left h).trans (map_neg f b).symm)
  have heq : y = f (b * (1 + a) / (1 - a)) := by
    rw [map_div₀, map_mul, map_add, map_sub, map_one]
    exact invert_fraction (f b) y (f a) hn hs he
  exact ⟨congrArg OnePoint.some heq, heq ▸ hy⟩

theorem infinite_of_zval_one (b : K) (hb : b ≠ 0) (v : HeightOneSpectrum (𝓞 K))
    (x : OnePoint (v.adicCompletion K)) (he : zval b v x = 1) : x = OnePoint.infty := by
  let f := algebraMap K (v.adicCompletion K)
  induction x using OnePoint.rec with
  | infty => rfl
  | coe y =>
    change (y - f b) / (y + f b) = 1 at he
    have hh : y + f b ≠ 0 := by
      intro h
      rw [h, div_zero] at he
      exact zero_ne_one he
    have he' := (div_eq_iff hh).mp he
    have hzero : f (2 * b) = 0 := by
      rw [map_mul, map_ofNat]
      linear_combination -he'
    exact (mul_ne_zero (by norm_num : (2 : K) ≠ 0) hb
      (f.injective (hzero.trans (map_zero f).symm))).elim

theorem sec9_1_rational_value_proved {K : Type*} [Field K] [NumberField K] (b : K) (hb : b ^ 2 = -19)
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
  have := sec9_1_units_finite_proved b hb hdeg
  let z : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ :=
    fun v => Units.mk0 (zval b v (ξ v)) (zval_ne_zero b v (ξ v) (hnohit v))
  obtain ⟨a, ha⟩ := sec9_1_descent_proved z hfin hkum
  by_cases h : a.val = 1
  · have hb0 : b ≠ 0 := by
      intro hn
      rw [hn] at hb
      norm_num at hb
    refine ⟨OnePoint.infty, fun v => infinite_of_zval_one b hb0 v (ξ v) ?_⟩
    exact (ha v).trans (by rw [h, map_one])
  have hloc (v : HeightOneSpectrum (𝓞 K)) :=
    invert_local b a.val h v (ξ v) (hrat v) (hnohit v).2 (ha v)
  obtain ⟨r, hr⟩ := rational_of_local b hb hdeg _ (fun v => (hloc v).2)
  refine ⟨(r : OnePoint ℚ), fun v => ?_⟩
  rw [(hloc v).1, ← hr, OnePoint.map_some]
  simp

end BirationalSectionQ
