-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.RingTheory.DedekindDomain.SelmerGroup
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.Filtration

public section
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum WithZero IsLocalRing
open scoped WithZero nonZeroDivisors Topology

/-!
# Simultaneous descent through all power quotients

A fixed finite set of candidates suffices once the divisors have been corrected.
All exponents can then be tested at once by multiplying one obstruction per candidate.
-/

namespace BirationalSectionQ.PowerDescent

variable {ι G : Type*} [CommGroup G] {L : ι → Type*} [∀ i, CommGroup (L i)]

/-- For a finite family, local agreement modulo every positive power forces one
member to agree at every place. The candidate may initially depend on the exponent. -/
theorem finite_choice (loc : ∀ i, G →* L i) (z : ∀ i, L i)
    (sep : ∀ i (x : L i), (∀ n : ℕ, 0 < n → ∃ y, x = y ^ n) → x = 1)
    (S : Set G) (hS : S.Finite)
    (approx : ∀ n : ℕ, 0 < n → ∃ a ∈ S, ∀ i, ∃ y, z i / loc i a = y ^ n) :
    ∃ a : G, ∀ i, loc i a = z i := by
  classical
  have := hS.fintype
  by_contra h
  have bad : ∀ a : S, ∃ n : ℕ, 0 < n ∧ ¬ (∀ i, ∃ y, z i / loc i a = y ^ n) := by
    intro a
    by_contra! good
    apply h
    refine ⟨a, fun i => ?_⟩
    exact (div_eq_one.mp (sep i _ (fun n hn => good n hn i))).symm
  choose n hn hbad using bad
  obtain ⟨a, ha, hy⟩ := approx (∏ b : S, n b) (Finset.prod_pos fun b _ => hn b)
  let c : S := ⟨a, ha⟩
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ c)
  apply hbad c
  intro i
  obtain ⟨y, heq⟩ := hy i
  rw [hm, Nat.mul_comm, pow_mul] at heq
  exact ⟨y ^ m, heq⟩

/-- Simultaneous local power descent. The global divisor map has finite fibres,
and every finite divisor becomes principal after multiplying by a fixed positive
integer. In particular the class number need not be one. -/
theorem global_of_local_powers (loc : ∀ i, G →* L i) (ord : ∀ i, L i →* Multiplicative ℤ)
    (supp : ∀ a, {i | ord i (loc i a) ≠ 1}.Finite)
    (fib : ∀ d : ι → Multiplicative ℤ, {a | ∀ i, ord i (loc i a) = d i}.Finite)
    (e : ℕ) (he : 0 < e)
    (principal : ∀ d : ι → Multiplicative ℤ, {i | d i ≠ 1}.Finite →
      ∃ b : G, ∀ i, ord i (loc i b) = d i ^ e)
    (sep : ∀ i (x : L i), (∀ n : ℕ, 0 < n → ∃ y, x = y ^ n) → x = 1)
    (z : ∀ i, L i) (hz : {i | ord i (z i) ≠ 1}.Finite)
    (approx : ∀ n : ℕ, 0 < n → ∃ a : G, ∀ i, ∃ y, z i / loc i a = y ^ n) :
    ∃ a : G, ∀ i, loc i a = z i := by
  apply finite_choice loc z sep _ (fib fun i => ord i (z i))
  intro n hn
  have hpos := Nat.mul_pos he hn
  obtain ⟨a, ha⟩ := approx (e * n) hpos
  choose y hy using ha
  have hval (i : ι) : ord i (z i) / ord i (loc i a) = ord i (y i) ^ (e * n) := by
    simpa only [map_div, map_pow] using congrArg (ord i) (hy i)
  have finite : {i | ord i (y i) ≠ 1}.Finite := by
    apply (hz.union (supp a)).subset
    intro i hi
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    apply hi
    apply (pow_eq_one_iff_left hpos.ne').mp
    rw [← hval i, h.1, h.2, div_one]
  obtain ⟨b, hb⟩ := principal (fun i => ord i (y i)) finite
  refine ⟨a * b ^ n, ?_, fun i => ⟨y i ^ e / loc i b, ?_⟩⟩
  · intro i
    rw [map_mul, map_pow, map_mul, map_pow, hb i, ← pow_mul, ← hval i, mul_div_cancel]
  · rw [map_mul, map_pow, div_mul_eq_div_div, hy i, pow_mul, div_pow]

end BirationalSectionQ.PowerDescent

/-!
## Divisor correction at the finite places of a number field

Mathlib's multiplicative valuation uses minus the exponent of the prime in the
principal fractional ideal. The correction uses the class number to clear
arbitrary divisor classes, so principality of the integer ring is unnecessary.
-/

namespace BirationalSectionQ.PowerDescent

variable {K : Type*} [Field K] [NumberField K]

@[expose] def localization (v : HeightOneSpectrum (𝓞 K)) : Kˣ →* (v.adicCompletion K)ˣ :=
  Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom

def orderAt (v : HeightOneSpectrum (𝓞 K)) : (v.adicCompletion K)ˣ →* Multiplicative ℤ :=
  unitsWithZeroEquiv.toMonoidHom.comp (Units.map Valued.v.toMonoidHom)

theorem orderAt_coe (v : HeightOneSpectrum (𝓞 K)) (x : (v.adicCompletion K)ˣ) :
    (orderAt v x : ℤᵐ⁰) = Valued.v x.val :=
  coe_unzero _

theorem orderAt_global (v : HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    orderAt v (localization v a) = v.valuationOfNeZero a := by
  rw [← WithZero.coe_inj, orderAt_coe, valuationOfNeZero_eq]
  exact valuedAdicCompletion_eq_valuation' v a.val

theorem orderAt_count (v : HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    (orderAt v (localization v a)).toAdd =
      -FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ a.val) := by
  rw [orderAt_global]
  let p := IsLocalization.sec (𝓞 K)⁰ a.val
  have heq : FractionalIdeal.spanSingleton (𝓞 K)⁰ a.val =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ ((algebraMap (𝓞 K) K) p.2)⁻¹ *
        ↑(Ideal.span {p.1}) := by
    rw [FractionalIdeal.coeIdeal_span_singleton, ← map_mul, mul_comm, ← div_eq_mul_inv,
      ← IsFractionRing.mk'_eq_div p.2]
    exact congrArg _ (IsLocalization.mk'_sec K a.val).symm
  rw [FractionalIdeal.count_well_defined K v
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr a.ne_zero) heq]
  exact (neg_sub_neg _ _).trans (neg_sub _ _).symm

theorem support_finite (a : Kˣ) :
    {v : HeightOneSpectrum (𝓞 K) | orderAt v (localization v a) ≠ 1}.Finite := by
  have h := FractionalIdeal.finite_factors (FractionalIdeal.spanSingleton (𝓞 K)⁰ a.val)
  rw [Filter.eventually_cofinite] at h
  apply h.subset
  intro v hv heq
  apply hv
  apply Multiplicative.toAdd.injective
  rw [orderAt_count, heq, neg_zero]
  rfl

theorem unit_of_divisor_zero (a : Kˣ)
    (h : ∀ v : HeightOneSpectrum (𝓞 K), orderAt v (localization v a) = 1) :
    ∃ u : (𝓞 K)ˣ, Units.map (algebraMap (𝓞 K) K).toMonoidHom u = a := by
  have hv (v : HeightOneSpectrum (𝓞 K)) : v.valuation K a.val = 1 := by
    rw [← valuationOfNeZero_eq, ← orderAt_global, h, WithZero.coe_one]
  obtain ⟨x, hx⟩ := mem_integers_of_valuation_le_one K a.val (fun v => (hv v).le)
  obtain ⟨y, hy⟩ := mem_integers_of_valuation_le_one (R := 𝓞 K) K (a.val)⁻¹
    (fun v => by rw [map_inv₀, hv, inv_one])
  have hxy : x * y = 1 := by
    apply IsFractionRing.injective (𝓞 K) K
    rw [map_mul, hx, hy, mul_inv_cancel₀ a.ne_zero, map_one]
  exact ⟨⟨x, y, hxy, (mul_comm _ _).trans hxy⟩, Units.ext hx⟩

theorem finite_divisor_fibre [Finite (𝓞 K)ˣ] (d : HeightOneSpectrum (𝓞 K) → Multiplicative ℤ) :
    {a : Kˣ | ∀ v, orderAt v (localization v a) = d v}.Finite := by
  classical
  by_cases h : ∃ a : Kˣ, ∀ v, orderAt v (localization v a) = d v
  · obtain ⟨a, ha⟩ := h
    apply (Set.finite_range fun u : (𝓞 K)ˣ =>
      Units.map (algebraMap (𝓞 K) K).toMonoidHom u * a).subset
    intro b hb
    obtain ⟨u, hu⟩ := unit_of_divisor_zero (b / a) (fun v => by
      simp only [map_div, hb v, ha v, div_self'])
    exact ⟨u, (congrArg (· * a) hu).trans (div_mul_cancel b a)⟩
  · exact Set.finite_empty.subset fun a ha => (h ⟨a, ha⟩).elim

theorem principal_multiple (d : HeightOneSpectrum (𝓞 K) → Multiplicative ℤ)
    (hd : {v | d v ≠ 1}.Finite) :
    ∃ b : Kˣ, ∀ v, orderAt v (localization v b) = d v ^ classNumber K := by
  classical
  let f := fun v => -(d v).toAdd
  have hf : ∀ᶠ v in Filter.cofinite, f v = 0 := by
    rw [Filter.eventually_cofinite]
    exact hd.subset fun v hv he => hv (by simp [f, he])
  let I := ∏ᶠ v : HeightOneSpectrum (𝓞 K), (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ f v
  have hI : I ≠ 0 := finprod_ne_zero fun v =>
    zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)
  let u := Units.mk0 I hI
  have hc : ClassGroup.mk K (u ^ classNumber K) = 1 := by
    rw [map_pow]
    exact pow_card_eq_one
  obtain ⟨b, hb⟩ := (FractionalIdeal.isPrincipal_iff _).mp (ClassGroup.mk_eq_one_iff.mp hc)
  have hb0 : b ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mp
    (hb ▸ (u ^ classNumber K).ne_zero)
  change I ^ classNumber K = FractionalIdeal.spanSingleton (𝓞 K)⁰ b at hb
  refine ⟨Units.mk0 b hb0, fun v => ?_⟩
  apply Multiplicative.toAdd.injective
  rw [orderAt_count, Units.val_mk0, ← hb, FractionalIdeal.count_pow,
    FractionalIdeal.count_finprod K v f hf, Int.toAdd_pow]
  simp [f, mul_comm]

end BirationalSectionQ.PowerDescent

/-!
## Separation of powers in the finite completions

Global integers exhaust the residue field. In the local unit group each finite
congruence quotient kills some power. Their kernels intersect trivially by the
Krull intersection theorem.
-/

namespace BirationalSectionQ.PowerDescent

variable {K : Type*} [Field K] [NumberField K]

/-- A closure point can be approximated inside its open residue ball. -/
theorem close_point {F : Type*} [Field F] [Valued F ℤᵐ⁰] (x : F)
    (s : Set F) (hx : x ∈ closure s) : ∃ y ∈ s, Valued.v (y - x) < 1 := by
  have h : {y | Valued.v (y - x) < 1} ∈ 𝓝 x :=
    Valued.mem_nhds.mpr ⟨1, fun _ hy => Valued.v.restrict_lt_one_iff.mp hy⟩
  obtain ⟨y, hy, hys⟩ := mem_closure_iff_nhds.mp hx _ h
  exact ⟨y, hys, hy⟩

theorem integer_approx (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletionIntegers K) :
    ∃ a : 𝓞 K, algebraMap (𝓞 K) (v.adicCompletionIntegers K) a - x ∈
      maximalIdeal (v.adicCompletionIntegers K) := by
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ :=
    close_point x.val _ (denseRange_algebraMap K v x.val)
  let f := algebraMap K (v.adicCompletion K)
  have hres (a : K) : Valued.v (f a) = v.valuation K a :=
    valuedAdicCompletion_eq_valuation' v a
  have ht' : v.valuation K t ≤ 1 := by
    rw [← hres, ← sub_add_cancel (f t) x.val]
    exact (Valued.v.map_add _ _).trans (max_le ht.le x.property)
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer ht' 1
  refine ⟨a, (Valuation.mem_maximalIdeal_iff _ Valued.v).mpr ?_⟩
  change Valued.v (f (algebraMap (𝓞 K) K a) - x.val) < 1
  rw [← sub_add_sub_cancel _ (f t)]
  apply lt_of_le_of_lt (Valued.v.map_add _ _)
  rw [← map_sub, hres]
  exact max_lt ha ht

theorem finite_residue (v : HeightOneSpectrum (𝓞 K)) :
    Finite (ResidueField (v.adicCompletionIntegers K)) := by
  let A := v.adicCompletionIntegers K
  let g := (residue A).comp (algebraMap (𝓞 K) A)
  have sur : Function.Surjective g := by
    intro y
    obtain ⟨x, rfl⟩ := residue_surjective y
    obtain ⟨a, ha⟩ := integer_approx v x
    exact ⟨a, Ideal.Quotient.eq.mpr ha⟩
  have hker : RingHom.ker g ≠ ⊥ := by
    intro h
    apply v.ne_bot
    apply le_bot_iff.mp
    intro a ha
    apply h ▸ (show a ∈ RingHom.ker g from ?_)
    change Ideal.Quotient.mk (maximalIdeal A) (algebraMap (𝓞 K) A a) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (Valuation.mem_maximalIdeal_iff _ Valued.v).mpr
    rw [algebraMap_adicCompletionIntegers_apply, valuedAdicCompletion_eq_valuation']
    exact (v.valuation_lt_one_iff_mem (K := K) a).mpr ha
  have := Ring.HasFiniteQuotients.finiteQuotient hker
  exact Finite.of_surjective _ (RingHom.quotientKerEquivOfSurjective sur).surjective

theorem separated_units {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [Finite (ResidueField A)] (x : Aˣ) (hx : ∀ n : ℕ, 0 < n → ∃ y : Aˣ, x = y ^ n) :
    x = 1 := by
  apply Units.ext
  change (x : A) = 1
  apply sub_eq_zero.mp
  rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal A)
    Ideal.IsPrime.ne_top']
  refine Ideal.mem_iInf.mpr fun r => ?_
  let I := maximalIdeal A ^ r
  let f := Units.map (Ideal.Quotient.mk I).toMonoidHom
  obtain ⟨y, hy⟩ := hx (Nat.card (A ⧸ I)ˣ) Nat.card_pos
  apply Ideal.Quotient.eq.mp
  rw [map_one]
  have he : f x = 1 := by rw [hy, map_pow, pow_card_eq_one']
  exact congrArg Units.val he

theorem order_one_of_all_powers (a : Multiplicative ℤ)
    (h : ∀ n : ℕ, 0 < n → ∃ b : Multiplicative ℤ, a = b ^ n) : a = 1 := by
  apply Multiplicative.toAdd.injective
  change a.toAdd = 0
  by_contra hne
  let m := a.toAdd.natAbs + 1
  obtain ⟨b, hb⟩ := h m (Nat.succ_pos _)
  have hd : (m : ℤ) ∣ a.toAdd := by
    rw [hb, Int.toAdd_pow]
    exact dvd_mul_left _ _
  have hn : m ∣ a.toAdd.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
  exact (Nat.not_succ_le_self _) (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hn)

/-- The intersection of all positive power subgroups in a finite completion is trivial. -/
theorem local_separation (v : HeightOneSpectrum (𝓞 K)) (x : (v.adicCompletion K)ˣ)
    (hx : ∀ n : ℕ, 0 < n → ∃ y, x = y ^ n) : x = 1 := by
  have hval : orderAt v x = 1 := by
    apply order_one_of_all_powers
    intro n hn
    obtain ⟨y, hy⟩ := hx n hn
    exact ⟨orderAt v y, by rw [hy, map_pow]⟩
  have hunit (z : (v.adicCompletion K)ˣ) (hz : orderAt v z = 1) :
      ∃ u : (v.adicCompletionIntegers K)ˣ, (u.val : v.adicCompletion K) = z.val := by
    have h : Valued.v z.val = 1 := by rw [← orderAt_coe, hz, WithZero.coe_one]
    let a : v.adicCompletionIntegers K := ⟨z.val, h.le⟩
    have ha : IsUnit a := adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr h
    exact ⟨ha.unit, rfl⟩
  have := finite_residue v
  obtain ⟨u, hu⟩ := hunit x hval
  have hone : u = 1 := by
    apply separated_units
    intro n hn
    obtain ⟨y, hy⟩ := hx n hn
    rw [hy, map_pow] at hval
    obtain ⟨w, hw⟩ := hunit y ((pow_eq_one_iff_left hn.ne').mp hval)
    refine ⟨w, Units.ext (Subtype.ext ?_)⟩
    change (u.val : v.adicCompletion K) = (w.val : v.adicCompletion K) ^ n
    rw [hu, hw, hy]
    rfl
  exact Units.ext (by rw [← hu, hone]; rfl)

/-- Local power descent for all number fields with finite unit group. -/
theorem descent [Finite (𝓞 K)ˣ] (z : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ)
    (hz : {v | Valued.v (z v).val ≠ 1}.Finite)
    (hc : ∀ n : ℕ, 0 < n → ∃ a : Kˣ, ∀ v, ∃ y : (v.adicCompletion K)ˣ,
      z v / localization v a = y ^ n) :
    ∃ a : Kˣ, ∀ v, localization v a = z v := by
  have hs : {v | orderAt v (z v) ≠ 1}.Finite := by
    apply hz.subset
    intro v hv he
    apply hv
    rw [← WithZero.coe_inj, orderAt_coe, he, WithZero.coe_one]
  exact global_of_local_powers (G := Kˣ) (ι := HeightOneSpectrum (𝓞 K))
    (L := fun v => (v.adicCompletion K)ˣ)
    localization orderAt support_finite finite_divisor_fibre
    (classNumber K) (classNumber_pos K) principal_multiple local_separation z hs hc

end BirationalSectionQ.PowerDescent
