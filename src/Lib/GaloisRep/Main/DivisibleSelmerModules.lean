module

import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Selmer.Basic
public import Lib.GaloisRep.Main.SelmerModules
public import Lib.General.Algebra.BlockFittingBound

/-!
# Selmer modules with divisible coefficients

`O` is a discrete valuation ring and `New.Selmer.DivisibleQuot O` is the module `Frac(O) / O`. For a
matrix-valued function `ρ` on the Galois group `Gal(Ω/E)` of `Ω` over the number field `E`
(`EmbeddedNumberField E`) with entries in `O` and `a ≠ 0`, the Selmer module with coefficients in
`O / a` is identified with the `a`-torsion of the Selmer module with coefficients in `Frac(O) / O`,
so it is no longer than the latter.

Migrated onto `TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Selmer.Basic`.
-/

@[expose] public section

noncomputable section

namespace New.Selmer

section SelmerLevels

open Module Submodule Ideal IsDiscreteValuationRing LinearMap
open scoped Matrix.Module

variable {O : Type} [CommRing O]
  {E n : Type} [Field E] [EmbeddedNumberField E] [Fintype n] [DecidableEq n]
  (ρ : Gal(Ω/E) → Matrix n n O) (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n O))
  {B B' : Type} [AddCommGroup B] [Module O B] [AddCommGroup B'] [Module O B']

private lemma selmerModule_eq_cocycleSelmerModule :
    selmerModule ρ S L B =
      TauCeti.cocycleSelmerModule O (n → B) ρ (inertiaAbove Sᶜ) L := by
  ext z
  have hrel (R : Gal(Ω/E) →₀ Matrix n n O) :
      relEval B R z = Finsupp.linearCombination (Matrix n n O) z R := rfl
  have hcoc : z ∈ obeying (cocycleRelations ρ) B ↔ ∀ g h, z (g * h) = z g + ρ g • z h :=
    mem_obeying_cocycleRelations
  rw [mem_obeying] at hcoc
  have hloc : z ∈ locConst (O := O) (n → B) ↔ IsLocallyConstant z := Iff.rfl
  simp only [selmerModule, Submodule.mem_inf, mem_obeying, Set.mem_union, or_imp, forall_and,
    Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, hrel,
    Finsupp.linearCombination_single (R := Matrix n n O), one_smul,
    TauCeti.mem_cocycleSelmerModule_iff, hloc]
  tauto

section InjectiveCoeffMap

variable {f : B →ₗ[O] B'} (hf : Function.Injective f)
include hf

/-- An injective map `f` of coefficient modules preserves and reflects the Selmer conditions:
`f ∘ z` is in the Selmer module (the locally constant cocycles for `ρ` that are unramified outside
the set `S` of finite places and obey the relations `L`) if and only if `z` is. -/
lemma comp_mem_selmerModule_iff {z : Gal(Ω/E) → n → B} :
    (fun (g : Gal(Ω/E)) (i : n) ↦ f (z g i)) ∈ selmerModule ρ S L B' ↔
      z ∈ selmerModule ρ S L B := by
  have hfun : (fun (g : Gal(Ω/E)) (i : n) ↦ f (z g i)) = (f.mapMatrixModule n) ∘ z := rfl
  rw [hfun, selmerModule_eq_cocycleSelmerModule, selmerModule_eq_cocycleSelmerModule]
  exact TauCeti.comp_mem_cocycleSelmerModule_iff (LinearMap.mapMatrixModule_injective hf)

/-- The map of Selmer modules `z ↦ f ∘ z` induced by an injective map `f` of coefficient
modules. -/
def selmerModuleMapOfInjective :
    selmerModule ρ S L B →ₗ[O] selmerModule ρ S L B' :=
  ((f.compLeft n).compLeft Gal(Ω/E)).restrict fun (_ : Gal(Ω/E) → n → B) hz ↦
    (comp_mem_selmerModule_iff ρ S L hf).2 hz

/-- An injective map of coefficient modules induces an injective map of Selmer modules. -/
lemma selmerModuleMapOfInjective_injective :
    Function.Injective (selmerModuleMapOfInjective ρ S L hf) :=
  fun _ _ h ↦ Subtype.ext (hf.comp_left.comp_left (congrArg Subtype.val h))

end InjectiveCoeffMap

private lemma range_eq_torsionBy_of_onto {a : O} {f : QuotSpan a →ₗ[O] B}
    (h_onto : ∀ y : B, a • y = 0 → ∃ x : QuotSpan a, f x = y) :
    LinearMap.range f = torsionBy O B a := by
  ext y
  refine ⟨?_, h_onto y⟩
  rintro ⟨x, rfl⟩
  rw [mem_torsionBy_iff, ← map_smul]
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h0 : a • Ideal.Quotient.mk (Ideal.span {a}) r = 0 := by
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right r _ (Ideal.subset_span rfl)
  rw [h0, map_zero]

/-- If `f` identifies `O / a` (that is, `QuotSpan a`) with the `a`-torsion of `B`, then composition
with `f` maps the Selmer module (cocycles for `ρ` unramified outside `S` that obey the relations
`L`) with coefficients in `O / a` onto the `a`-torsion of the one with coefficients in `B`. -/
lemma range_selmerModuleMapOfInjective {a : O} {f : QuotSpan a →ₗ[O] B}
    (hf : Function.Injective f) (h_onto : ∀ y : B, a • y = 0 → ∃ x : QuotSpan a, f x = y) :
    (selmerModuleMapOfInjective ρ S L hf).range = torsionBy O (selmerModule ρ S L B) a := by
  have h := TauCeti.range_cocycleSelmerModuleMap_mapMatrixModule ρ (inertiaAbove Sᶜ) L hf
    (range_eq_torsionBy_of_onto h_onto)
  have hB : selmerModule ρ S L B =
      TauCeti.cocycleSelmerModule O (n → B) ρ (inertiaAbove Sᶜ) L :=
    selmerModule_eq_cocycleSelmerModule ρ S L
  have hQ : selmerModule ρ S L (QuotSpan a) =
      TauCeti.cocycleSelmerModule O (n → QuotSpan a) ρ (inertiaAbove Sᶜ) L :=
    selmerModule_eq_cocycleSelmerModule ρ S L
  ext ⟨z, hz⟩
  have hmem := Submodule.ext_iff.1 h ⟨z, hB ▸ hz⟩
  simp only [LinearMap.mem_range, Subtype.ext_iff, mem_torsionBy_iff, Submodule.coe_smul,
    ZeroMemClass.coe_zero, TauCeti.coe_cocycleSelmerModuleMap_apply] at hmem ⊢
  rw [← hmem]
  constructor
  · rintro ⟨⟨w, hw⟩, hwf⟩
    exact ⟨⟨w, hQ ▸ hw⟩, hwf⟩
  · rintro ⟨⟨w, hw⟩, hwf⟩
    exact ⟨⟨w, hQ.symm ▸ hw⟩, hwf⟩

/-- If `f` identifies `O / a` (that is, `QuotSpan a`) with the `a`-torsion of `B`, then the Selmer
module (cocycles for `ρ` unramified outside `S` that obey the relations `L`, not classes) with
coefficients in `O / a` has the length of the `a`-torsion of the one with coefficients in `B`. -/
lemma length_torsionBy_selmerModule {a : O} {f : QuotSpan a →ₗ[O] B}
    (hf : Function.Injective f) (h_onto : ∀ y : B, a • y = 0 → ∃ x : QuotSpan a, f x = y) :
    length O (torsionBy O (selmerModule ρ S L B) a) =
      length O (selmerModule ρ S L (QuotSpan a)) := by
  rw [selmerModule_eq_cocycleSelmerModule, selmerModule_eq_cocycleSelmerModule]
  exact (TauCeti.length_cocycleSelmerModule_eq_length_torsionBy
    (LinearMap.mapMatrixModule_injective hf)
    (TauCeti.range_restrictScalars_mapMatrixModule (range_eq_torsionBy_of_onto h_onto))).symm

variable [DVR O]

/-- For `a ≠ 0`, the Selmer module (cocycles for `ρ` unramified outside `S` that obey the relations
`L`) with coefficients in `O / a` has the length of the `a`-torsion of the Selmer module with
coefficients in `DivisibleQuot O = Frac(O) / O`. -/
lemma length_torsionBy_selmerModule_divisibleQuot {a : O} (ha : a ≠ 0) :
    length O (torsionBy O (selmerModule ρ S L (DivisibleQuot O)) a) =
      length O (selmerModule ρ S L (QuotSpan a)) := by
  change length O (torsionBy O
      (selmerModule ρ S L (FractionRing O ⧸ (1 : Submodule O (FractionRing O)))) a) = _
  rw [Submodule.one_eq_range, selmerModule_eq_cocycleSelmerModule,
    selmerModule_eq_cocycleSelmerModule]
  exact (TauCeti.length_cocycleSelmerModule_quotient_eq_length_torsionBy (K := FractionRing O)
    ρ (inertiaAbove Sᶜ) L ha).symm

/-- For `a ≠ 0`, the Selmer module (cocycles for `ρ` unramified outside `S` that obey the relations
`L`) with coefficients in `O / a` is no longer than the one with coefficients in
`DivisibleQuot O = Frac(O) / O`, by the injective map on coefficients. -/
lemma length_selmerModule_le_divisibleQuot {a : O} (ha : a ≠ 0) :
    length O (selmerModule ρ S L (QuotSpan a)) ≤
      length O (selmerModule ρ S L (DivisibleQuot O)) := by
  change _ ≤ length O (selmerModule ρ S L (FractionRing O ⧸ (1 : Submodule O (FractionRing O))))
  rw [Submodule.one_eq_range, selmerModule_eq_cocycleSelmerModule,
    selmerModule_eq_cocycleSelmerModule]
  exact TauCeti.length_cocycleSelmerModule_quotient_le (K := FractionRing O)
    ρ (inertiaAbove Sᶜ) L ha

end SelmerLevels

section DivisibleLength

variable {E O n : Type} [Field E] [EmbeddedNumberField E] [CommRing O] [Fintype n] [DecidableEq n]
  {ρ : Gal(Ω/E) → Matrix n n O} {S : Set (FinPlace E)} {L : Set (Gal(Ω/E) →₀ Matrix n n O)}

variable (ρ S L) in
/-- For an embedded number field `E`, the length over `O` of the Selmer module with coefficients
in `Frac(O) / O`: the locally constant cocycles for `ρ`
that are unramified outside `S` and obey the relations `L`. -/
noncomputable def divisibleSelmerLength : ℕ∞ :=
  Module.length O (selmerModule ρ S L (DivisibleQuot O))

/-- Let `E` be an embedded number field and `a ≠ 0`. The Selmer module (cocycles for `ρ` unramified
outside `S` that obey the relations `L`) with coefficients in `O / a` has length at most
`divisibleSelmerLength ρ S L`, the length of the one with coefficients in `Frac(O) / O`. -/
lemma length_le_divisibleSelmerLength [DVR O] {a : O} (ha : a ≠ 0) :
    Module.length O (selmerModule ρ S L (QuotSpan a)) ≤ divisibleSelmerLength ρ S L :=
  length_selmerModule_le_divisibleQuot ρ S L ha

end DivisibleLength

end New.Selmer

end
