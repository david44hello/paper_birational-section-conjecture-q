-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BirationalSectionQ.Defs.Core
public import Mathlib.FieldTheory.Galois.Basic
import BirationalSectionQ.Proofs.Torus
import BirationalSectionQ.Proofs.Prolongation
import BirationalSectionQ.Proofs.Uniqueness
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

public section
namespace BirationalSectionQ
open IsDedekindDomain NumberField

/-!
# Constructing the rational place from the evaluations

Use one common place for all elements of the fixed field. After the power
descent, each finite value there is rational. The elements with finite values
form a valuation ring because reciprocals of poles vanish. A value of zero
forces a nonunit, so the residue field is rational.
-/

namespace LocalData

/-- An extension containing the given function field has nonrational elements. -/
theorem nonconstant {F L : Type*} [Field F] [CharZero F] [Field L] [CharZero L]
    [Algebra F L] (hF : IsCurveFunctionField F) :
    ∃ x : L, ∀ r : ℚ, x ≠ r := by
  by_contra! h
  have halg : Algebra.IsAlgebraic ℚ F := by
    constructor
    intro x
    obtain ⟨r, hr⟩ := h (algebraMap F L x)
    have he : x = (r : F) := (algebraMap F L).injective (by rw [hr, map_ratCast])
    rw [he]
    exact isAlgebraic_algebraMap r
  exact zero_ne_one ((trdeg_eq_zero_iff.mpr halg).symm.trans hF.trdeg_one)

/-- An evaluation with rational finite values defines a rational place. -/
theorem rational_place {L E : Type*} [Field L] [CharZero L] [Field E] [CharZero E]
    (hne : ∃ x : L, ∀ r : ℚ, x ≠ r) (ev : L → OnePoint E)
    (hconst : ∀ r : ℚ, ev r = ((r : E) : OnePoint E))
    (hops : ∀ (x y : L) (u t : E), ev x = ↑u → ev y = ↑t →
      ev (x - y) = ↑(u - t) ∧ ev (x * y) = ↑(u * t))
    (hpole : ∀ x, ev x = OnePoint.infty → ev x⁻¹ = ↑(0 : E))
    (hval : ∀ x, ev x = OnePoint.infty ∨ ∃ r : ℚ, ev x = ((r : E) : OnePoint E)) :
    ∃ B : ValuationSubring L, IsRationalPlace L B := by
  let S := {x : L | ∃ u : E, ev x = ↑u}
  have hz : ev 0 = ↑(0 : E) := by simpa using hconst 0
  have ho : ev 1 = ↑(1 : E) := by simpa using hconst 1
  have hsub : ∀ {x y : L}, x ∈ S → y ∈ S → x - y ∈ S := by
    rintro x y ⟨u, hu⟩ ⟨t, ht⟩
    exact ⟨u - t, (hops x y u t hu ht).1⟩
  have hneg : ∀ {x : L}, x ∈ S → -x ∈ S := fun hx => by
    simpa only [zero_sub] using hsub (show (0 : L) ∈ S from ⟨0, hz⟩) hx
  let B : ValuationSubring L := {
    carrier := S
    zero_mem' := ⟨0, hz⟩
    one_mem' := ⟨1, ho⟩
    neg_mem' := hneg
    add_mem' := fun hx hy => by simpa only [sub_neg_eq_add] using hsub hx (hneg hy)
    mul_mem' := by
      rintro x y ⟨u, hu⟩ ⟨t, ht⟩
      exact ⟨u * t, (hops x y u t hu ht).2⟩
    mem_or_inv_mem' := fun x => (hval x).elim (fun h => .inr ⟨0, hpole x h⟩)
      (fun ⟨r, hr⟩ => .inl ⟨r, hr⟩) }
  have zero_value (x : L) (hx : ev x = ↑(0 : E)) : x ∈ B.nonunits := by
    rw [B.mem_nonunits_iff_or]
    by_cases hx0 : x = 0
    · exact .inl hx0
    right
    rintro ⟨u, hu⟩
    have h := (hops x x⁻¹ 0 u hx hu).2
    rw [mul_inv_cancel₀ hx0, ho, zero_mul] at h
    exact one_ne_zero (OnePoint.coe_injective h)
  have hr (x : L) (hx : x ∈ B) : ∃ r : ℚ, x - (r : L) ∈ B.nonunits := by
    obtain ⟨u, hu⟩ := hx
    obtain ⟨r, he⟩ := (hval x).resolve_left (hu.symm ▸ OnePoint.coe_ne_infty u)
    refine ⟨r, zero_value _ ?_⟩
    simpa only [sub_self] using (hops x r r r he (hconst r)).1
  refine ⟨B, fun r => ⟨r, hconst r⟩, ?_, hr⟩
  intro htop
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, h⟩ := hr x (by rw [htop]; trivial)
  rw [B.mem_nonunits_iff_or, htop] at h
  exact hx r (sub_eq_zero.mp (h.resolve_right fun hn => hn trivial))

end LocalData

/-- **Theorem 1 reduced to local data.** The premises use the paper's own local
evaluations (Lemma 2.1), avoidance (Proposition 8.1), finite support (12), and
Kummer comparisons (15). Their existence for a given section is not formalized.
This is a conditional reduction, not a proof of Theorem 1. The place operations
are needed only at one finite place of the quadratic field. -/
theorem theorem1_from_local_data_proved (F : Type*) [Field F] [CharZero F]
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
  let L := IntermediateField.fixedField s.range
  have hval (x : L) : ξ x w = OnePoint.infty ∨
      ∃ r : ℚ, ξ x w = ((r : w.adicCompletion K) : OnePoint _) := by
    by_cases h : ∃ r : ℚ, x = r
    · obtain ⟨r, rfl⟩ := h
      exact .inr ⟨r, hconst r⟩
    obtain ⟨hrat, hnohit, hfin, hkum⟩ := hlocal x (not_exists.mp h)
    obtain ⟨q, hq⟩ := sec9_1_rational_value_proved b hb hdeg (ξ x) hrat hnohit hfin hkum
    induction q using OnePoint.rec with
    | infty => exact .inl (hq w)
    | coe r =>
      have hmap : algebraMap ℚ (w.adicCompletion K) r = (r : w.adicCompletion K) :=
        map_ratCast (algebraMap ℚ (w.adicCompletion K)) r
      exact .inr ⟨r, (hq w).trans (congrArg OnePoint.some hmap)⟩
  have : CharZero (w.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (w.adicCompletion K)).injective
  obtain ⟨B, hB⟩ := LocalData.rational_place (LocalData.nonconstant (L := L) hF)
    (fun x => ξ x w) hconst hops hpole hval
  have hA := sec9_2_centre_of_place_proved F s hs hc B hB
  exact ⟨_, hA, fun A h => theorem1_centre_unique_proved F s hs A _ h hA⟩

end BirationalSectionQ
