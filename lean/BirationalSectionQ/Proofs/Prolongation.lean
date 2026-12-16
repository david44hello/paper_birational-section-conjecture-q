-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BirationalSectionQ.Defs.Core
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Algebra.BigOperators.Field

/-!
# Prolonging a rational place on the section field

The closed image of the section has trivial kernel on the algebraic constants.
Consequently these constants generate the algebraic closure over the fixed field.
For a rational place of that field, the coefficients in an expansion in independent
constants test integrality term by term. This gives uniqueness of the prolongation,
so the section preserves it.
-/

public section
noncomputable section
namespace BirationalSectionQ
open IntermediateField ValuationSubring
open scoped Pointwise
namespace Prolongation

section Base
variable {L E : Type*} [Field L] [Field E]

/-- A valuation ring containing a field contains every element algebraic over it. -/
theorem mem_of_algebraic [Algebra L E] (W : ValuationSubring E)
    (hc : ∀ a : L, algebraMap L E a ∈ W) {x : E} (hx : IsAlgebraic L x) : x ∈ W := by
  let _ : Algebra L W := ((algebraMap L E).codRestrict W hc).toAlgebra
  have : IsScalarTower L W E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact Subring.isIntegrallyClosedIn_iff.mp (inferInstance : IsIntegrallyClosedIn W E)
    hx.isIntegral.tower_top

/-- Extend a valuation by dominating the local ring inside the larger field. -/
theorem extend (B : ValuationSubring L) (j : L →+* E) :
    ∃ W : ValuationSubring E, W.comap j = B := by
  let f := j.comp (algebraMap B L)
  obtain ⟨W, hW, hlocal⟩ := IsLocalRing.exists_factor_valuationRing f
  refine ⟨W, le_antisymm ?_ (fun x hx => hW ⟨x, hx⟩)⟩
  intro x hx
  by_contra h
  have hn : x ≠ 0 := fun he => h (he.symm ▸ B.zero_mem)
  let a : B := ⟨x⁻¹, (B.mem_or_inv_mem x).resolve_left h⟩
  have hu : IsUnit (f.codRestrict W.toSubring hW a) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨j x, hx⟩, Subtype.ext ?_⟩
    change j x⁻¹ * j x = 1
    rw [← map_mul, inv_mul_cancel₀ hn, map_one]
  have hnu : a ∈ IsLocalRing.maximalIdeal B :=
    B.coe_mem_nonunits_iff.mp (B.inv_mem_nonunits_iff.mpr (.inr h))
  exact hnu (IsUnit.of_map (f.codRestrict W.toSubring hW) a hu)

theorem nonunit_comap (W : ValuationSubring E) (j : L →+* E) (x : L) :
    x ∈ (W.comap j).nonunits ↔ j x ∈ W.nonunits := by
  rw [mem_nonunits_iff_or, mem_nonunits_iff_or, mem_comap, map_inv₀,
    map_eq_zero_iff j j.injective]

/-- The restriction of a nontrivial rational place along an algebraic extension
remains nontrivial and rational. -/
theorem restrict [CharZero L] [CharZero E] [Algebra L E] [Algebra.IsAlgebraic L E]
    (W : ValuationSubring E) (h : IsRationalPlace E W) :
    IsRationalPlace L (W.comap (algebraMap L E)) := by
  constructor
  · intro r
    rw [mem_comap, map_ratCast]
    exact h.contains_rat r
  · intro hh
    have hc (x : L) : algebraMap L E x ∈ W := mem_comap.mp
      (show x ∈ W.comap (algebraMap L E) from hh.symm ▸ (show x ∈ (⊤ : ValuationSubring L) from trivial))
    exact h.ne_top (top_unique fun x _ =>
      mem_of_algebraic W hc (Algebra.IsAlgebraic.isAlgebraic x))
  · intro x hx
    obtain ⟨r, hr⟩ := h.residue_rat _ (mem_comap.mp hx)
    exact ⟨r, (nonunit_comap ..).mpr (by rw [map_sub, map_ratCast]; exact hr)⟩

variable {F : Type*} [Field F] [CharZero F]

/-- A continuous section has closed image. Its fixed field together with the
algebraic constants generates the entire algebraic closure. -/
theorem generated (s : GalQ F →* GalF F) (hs : IsSection F s) (hc : Continuous s) :
    Algebra.adjoin (IntermediateField.fixedField s.range) (Qbar F : Set (Omega F)) = ⊤ := by
  let L := IntermediateField.fixedField s.range
  let M := IntermediateField.adjoin L (Qbar F : Set (Omega F))
  let N := M.restrictScalars F
  have hcl : IsClosed (s.range : Set (GalF F)) := (isCompact_range hc).isClosed
  let H : ClosedSubgroup (GalF F) := ⟨s.range, hcl⟩
  have him : L.fixingSubgroup = s.range := InfiniteGalois.fixingSubgroup_fixedField H
  have hker : N.fixingSubgroup = ⊥ := by
    apply eq_bot_iff.mpr
    intro g hg
    have hg' := (N.mem_fixingSubgroup_iff g).mp hg
    have hgL : g ∈ L.fixingSubgroup :=
      (L.mem_fixingSubgroup_iff g).mpr fun x hx => hg' x (M.algebraMap_mem ⟨x, hx⟩)
    rw [him] at hgL
    obtain ⟨σ, rfl⟩ := hgL
    have hσ : σ = 1 := by
      apply AlgEquiv.ext
      intro x
      apply Subtype.ext
      exact (hs σ x).symm.trans (hg' x (IntermediateField.subset_adjoin L _ x.property))
    rw [hσ, map_one]
    exact Subgroup.one_mem _
  have htop : N = ⊤ := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup N, hker, IntermediateField.fixedField_bot]
  apply IntermediateField.adjoin_eq_top_iff.mp
  apply IntermediateField.restrictScalars_injective F
  rw [IntermediateField.restrictScalars_top]
  exact htop

end Base

section Coefficients

variable {L E : Type*} [Field L] [CharZero L] [Field E] [CharZero E] [Algebra L E]
    (W : ValuationSubring E) (hB : IsRationalPlace L (W.comap (algebraMap L E)))

include hB

/-- At a prolongation of a rational place the residue of every integral element
of the base can be represented by a rational number. -/
theorem base_residue (a : L) (ha : algebraMap L E a ∈ W) :
    ∃ q : ℚ, algebraMap L E a - (q : E) ∈ W.nonunits := by
  obtain ⟨q, hq⟩ := hB.residue_rat a ha
  rw [nonunit_comap, map_sub, map_ratCast] at hq
  exact ⟨q, hq⟩

/-- Fix independent constants. If the coefficients are integral and the sum
has zero residue, every coefficient has zero residue. -/
theorem zero_residues (C : IntermediateField ℚ E) (hC : ∀ x ∈ C, x ∈ W)
    (S : Set E) (hs : S ⊆ C) (hi : LinearIndepOn ℚ id S)
    (t : Finset E) (ht : ↑t ⊆ S) (a : E → L)
    (ha : ∀ i ∈ t, algebraMap L E (a i) ∈ W)
    (hz : ∑ i ∈ t, a i • i ∈ W.nonunits) :
    ∀ i ∈ t, algebraMap L E (a i) ∈ W.nonunits := by
  classical
  have residues (i : E) : ∃ q : ℚ, i ∈ t → algebraMap L E (a i) - (q : E) ∈ W.nonunits := by
    by_cases h : i ∈ t
    · obtain ⟨q, hq⟩ := base_residue W hB (a i) (ha i h)
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun he => (h he).elim⟩
  choose q hq using residues
  have herr : ∑ i ∈ t, (algebraMap L E (a i) - (q i : E)) * i ∈ W.nonunits := by
    apply W.mem_nonunits_iff.mpr
    apply W.valuation.map_sum_lt one_ne_zero
    intro i hit
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le
      ((W.valuation_le_one_iff i).mpr (hC i (hs (ht hit))))) (W.mem_nonunits_iff.mp (hq i hit))
  have hzero : ∑ i ∈ t, q i • id i = (0 : E) := by
    have hsum := W.nonunits.sub_mem hz herr
    simp only [Algebra.smul_def, sub_mul, Finset.sum_sub_distrib, sub_sub_cancel] at hsum
    have hconst : ∑ i ∈ t, (q i : E) * i ∈ C :=
      sum_mem fun i hit => C.mul_mem (C.algebraMap_mem (q i)) (hs (ht hit))
    simp only [Algebra.smul_def, id_eq]
    exact (W.mem_nonunits_iff_or.mp hsum).resolve_right
      (fun hn => hn (hC _ (C.inv_mem hconst)))
  intro i hit
  have he := hq i hit
  rw [linearIndepOn_iff'.mp hi t q ht hzero i hit, Rat.cast_zero, sub_zero] at he
  exact he

/-- No cancellation at a coefficient of largest absolute value. Dividing by
it would produce a zero-residue sum with one coefficient equal to one. -/
theorem coefficients_mem (C : IntermediateField ℚ E) (hC : ∀ x ∈ C, x ∈ W)
    (S : Set E) (hs : S ⊆ C) (hi : LinearIndepOn ℚ id S)
    (t : Finset E) (ht : ↑t ⊆ S) (a : E → L)
    (hx : ∑ i ∈ t, a i • i ∈ W) :
    ∀ i ∈ t, algebraMap L E (a i) ∈ W := by
  intro k hk
  let f := algebraMap L E
  obtain ⟨j, hj, hmax⟩ := t.exists_max_image (fun i => W.valuation (f (a i))) ⟨k, hk⟩
  by_contra h
  have hlarge : 1 < W.valuation (f (a j)) :=
    lt_of_lt_of_le (lt_of_not_ge (mt (W.valuation_le_one_iff _).mp h)) (hmax k hk)
  have hj0 : a j ≠ 0 := by
    intro he
    rw [he, map_zero, map_zero] at hlarge
    exact not_lt.mpr zero_le hlarge
  have ha (i : E) (hit : i ∈ t) : f (a i / a j) ∈ W := by
    rw [← W.valuation_le_one_iff, map_div₀, map_div₀]
    exact div_le_one_of_le₀ (hmax i hit) zero_le
  have hsum : ∑ i ∈ t, (a i / a j) • i ∈ W.nonunits := by
    have he : ∑ i ∈ t, (a i / a j) • i = (∑ i ∈ t, a i • i) / f (a j) := by
      simp only [Algebra.smul_def, map_div₀, div_mul_eq_mul_div, Finset.sum_div, f]
    rw [he, W.mem_nonunits_iff, map_div₀, div_lt_one₀ (zero_lt_one.trans hlarge)]
    exact lt_of_le_of_lt ((W.valuation_le_one_iff _).mpr hx) hlarge
  have hz := zero_residues W hB C hC S hs hi t ht (fun i => a i / a j) ha hsum j hj
  rw [div_self hj0, map_one, W.mem_nonunits_iff, map_one] at hz
  exact lt_irrefl _ hz

end Coefficients

variable {L E : Type*} [Field L] [CharZero L] [Field E] [CharZero E] [Algebra L E]

omit [CharZero L] in
theorem constants_mem (W : ValuationSubring E)
    (hB : IsRationalPlace L (W.comap (algebraMap L E))) :
    ∀ x ∈ algebraicClosure ℚ E, x ∈ W := by
  intro x hx
  apply mem_of_algebraic W _ (mem_algebraicClosure_iff.mp hx)
  intro q
  have h := ValuationSubring.mem_comap.mp (hB.contains_rat q)
  rw [map_ratCast] at h
  exact h

/-- Two extensions of a rational place agree on a field generated over the base
by algebraic constants. A rational basis of the constants spans over the base,
and the valuation ring can be tested one coefficient at a time. -/
theorem extension_le (hgen : Algebra.adjoin L (algebraicClosure ℚ E : Set E) = ⊤)
    (W U : ValuationSubring E) (hW : IsRationalPlace L (W.comap (algebraMap L E)))
    (he : W.comap (algebraMap L E) = U.comap (algebraMap L E)) : W ≤ U := by
  let C := algebraicClosure ℚ E
  obtain ⟨S, hS, hsp, hi⟩ := exists_linearIndependent ℚ (C : Set E)
  have hspan : C.toSubalgebra.toSubmodule = Submodule.span ℚ S :=
    (Submodule.span_eq _).symm.trans hsp.symm
  have hL := C.toSubalgebra.adjoin_eq_span_of_eq_span L hspan
  intro x hx
  have hx' : x ∈ Submodule.span L S := by
    rw [← hL]
    change x ∈ Algebra.adjoin L (algebraicClosure ℚ E : Set E)
    rw [hgen]
    trivial
  obtain ⟨a, t, ht, _, heq⟩ := Submodule.mem_span_iff_exists_finset_subset.mp hx'
  have hcoeff := coefficients_mem W hW C (constants_mem W hW) S hS hi t ht a (heq.symm ▸ hx)
  have hU : IsRationalPlace L (U.comap (algebraMap L E)) := he ▸ hW
  rw [← heq]
  refine sum_mem fun i hit => ?_
  rw [Algebra.smul_def]
  refine mul_mem ?_ (constants_mem U hU i (hS (ht hit)))
  exact ValuationSubring.mem_comap.mp (he ▸ ValuationSubring.mem_comap.mpr (hcoeff i hit))

end Prolongation

open Prolongation

/-- On the fixed field of a continuous section, every rational place admits
exactly one prolongation to the algebraic closure. -/
theorem sec9_2_unique_prolongation_proved (F : Type*) [Field F] [CharZero F]
    (s : GalQ F →* GalF F) (hs : IsSection F s) (hc : Continuous s)
    (B : ValuationSubring (IntermediateField.fixedField s.range))
    (hB : IsRationalPlace (IntermediateField.fixedField s.range) B) :
    ∃! W : ValuationSubring (Omega F),
      W.comap (algebraMap (IntermediateField.fixedField s.range) (Omega F)) = B := by
  let L := IntermediateField.fixedField s.range
  obtain ⟨W, hW⟩ := Prolongation.extend B (algebraMap L (Omega F))
  refine ⟨W, hW, fun U hU => ?_⟩
  have hgen := generated s hs hc
  exact le_antisymm (extension_le hgen U W (hU.symm ▸ hB) (hU.trans hW.symm))
    (extension_le hgen W U (hW.symm ▸ hB) (hW.trans hU.symm))

/-- The unique prolongation is preserved by every element of the image of the
section. Its restriction to the original function field is a rational centre. -/
theorem sec9_2_centre_of_place_proved (F : Type*) [Field F] [CharZero F]
    (s : GalQ F →* GalF F) (hs : IsSection F s) (hc : Continuous s)
    (B : ValuationSubring (IntermediateField.fixedField s.range))
    (hB : IsRationalPlace (IntermediateField.fixedField s.range) B) :
    IsCentre F s (B.comap (algebraMap F (IntermediateField.fixedField s.range))) := by
  let L := IntermediateField.fixedField s.range
  obtain ⟨W, hW, hu⟩ := sec9_2_unique_prolongation_proved F s hs hc B hB
  refine ⟨Prolongation.restrict B hB, W, ?_, fun σ => ?_⟩
  · rw [← hW, ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq F L (Omega F)]
  · apply MulAction.mem_stabilizer_iff.mpr
    apply hu
    rw [← hW]
    ext a
    rw [mem_comap, mem_comap, mem_smul_pointwise_iff_exists]
    have hfix : s σ • (algebraMap L (Omega F) a) = algebraMap L (Omega F) a :=
      (IntermediateField.mem_fixedField_iff s.range _).mp a.property (s σ) ⟨σ, rfl⟩
    constructor
    · rintro ⟨y, hy, heq⟩
      have hy' := (MulAction.injective (s σ)) (heq.trans hfix.symm)
      exact hy' ▸ hy
    · exact fun ha => ⟨_, ha, hfix⟩

end BirationalSectionQ
