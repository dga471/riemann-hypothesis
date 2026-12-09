module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.Topology.Algebra.Group.Subgroup
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Topology.Connected.Separation
import TauCeti.FieldTheory.Galois.IsProfiniteGaloisGroup
import TauCeti.Topology.Algebra.GroupAction.Discrete
public import Lib.ClassField.GaloisCohomology.ContinuousCocycles

/-!
# Profinite Galois groups: continuity, restriction maps and the Galois correspondence

Infinite Galois theory for an abstract group. `New.IsProGalois Γ K Ω` says that the profinite group
`Γ` acts on the Galois extension `Ω / K` as its Galois group, with open stabilisers. This covers
`Gal(Ω/K)` and its closed subgroups `H` (acting over the fixed field `New.fixedFieldOf H`) at once.
`Fact (IsOpen U)` and `IsClosed H` are used as instances on subgroups.

* `New.continuous_of_equivariant_emb`: a map between such groups that is compatible with a ring
  homomorphism of the top fields is continuous.
* `New.exists_galois_restrict`, `New.isClosedEmbedding_galois_restrict`,
  `New.isOpenEmbedding_galois_restrict`: restriction maps between Galois groups, along a map of the
  top fields or to a smaller base field. The parts of the second one are
  `New.isClosedEmbedding_of_smul_eq_smul`, `New.range_eq_fixingSubgroup_of_smul_eq_smul` and
  `New.index_range_eq_finrank_of_smul_eq_smul`.
* `New.fixedFieldOf_fixingSubgroup`, `New.fixingSubgroup_fixedFieldOf`, `New.finrank_fixedFieldOf`:
  the Galois correspondence between intermediate fields and closed subgroups, with degree equal to
  index.

Notions from other files:
* `New.DiscreteUnits.ofBase`: the homomorphism from K^× to the Γ-invariants of Ω^× (both written
  additively) induced by K → Ω.

## Relation to the literature

Known; see `Lib.ClassField.Places.LocalFields` for sources.
-/

public section

open Function MulSemiringAction InfiniteGalois Subgroup Units IntermediateField IsScalarTower Module
  Fact Subtype DFunLike MulAction Topology algebraMap

namespace New

/-- `Ω` is an algebraic closure of every field `K` of characteristic zero of which it is an
algebra. -/
instance {K : Type*} [Field K] [CharZero K] [Algebra K Ω] : IsAlgClosure K Ω where
  isAlgClosed := inferInstance
  isAlgebraic := .tower_top (K := ℚ) K

/-- A chosen embedding of the number field K into the fixed algebraic closure `Ω` of ℚ (the constant
of the instance above, not the section variable `Ω`). -/
@[expose] noncomputable def Ω.fieldEmb (K : Type*) [Field K] [NumberField K] : K →+* Ω :=
  Classical.ofNonempty

section

variable {Γ K Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω] [Algebra K Ω]
  (U : Subgroup Γ) [Fact (IsOpen (X := Γ) U)]

/-- The underlying subgroup `U.toSubgroup` of an open subgroup `U : OpenSubgroup Γ` is open,
recorded as a `Fact` instance. -/
instance (U : OpenSubgroup Γ) : Fact (IsOpen (X := Γ) U.toSubgroup) := ⟨U.isOpen⟩

/-- The Galois group of a Galois extension `Ω / K`, with its Krull topology, acts on `Ω` as its
profinite Galois group. -/
instance [IsGalois K Ω] : IsProGalois Gal(Ω/K) K Ω := ⟨stabilizer_isOpen_of_isIntegral⟩

/-- An open subgroup `U` of a topological group is closed. -/
instance [ContinuousMul Γ] : IsClosed (X := Γ) U := U.isClosed_of_isOpen out

end

variable {Γ K Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ Ω] [G : IsProGalois Γ K Ω]
  (H U : Subgroup Γ) [h : IsClosed (X := Γ) H] [Fact (IsOpen (X := Γ) U)]
  {Γ' L Ω' : Type*} [Group Γ'] [TopologicalSpace Γ'] [Field L] [Field Ω'] [Algebra L Ω']
  [MulSemiringAction Γ' Ω'] (j : Ω →+* Ω')

/-- A closed subgroup is the Galois group over its fixed field. -/
instance : @IsProGalois H (fixedFieldOf H) Ω _ _ _ inferInstance _ _ :=
  ⟨fun x ↦ (G.isOpen_stabilizer x).preimage_val⟩

private local instance : TauCeti.IsProfiniteGaloisGroup Γ K Ω where
  isOpen_stabilizer := G.isOpen_stabilizer

include G

/-! ### The topology of `Γ` and its action on `Ω` -/

/-- For each `x : Ω`, the orbit map `g ↦ g • x` on the profinite Galois group `Γ` is locally
constant. -/
lemma isLocallyConstant_smul (x : Ω) : IsLocallyConstant fun g : Γ ↦ g • x :=
  TauCeti.isLocallyConstant_smul_of_isOpen_stabilizer (G.isOpen_stabilizer x)

/-- The elements `g` of the profinite Galois group `Γ` such that `g • x` satisfies a given predicate
form a closed set. -/
lemma isClosed_setOf_smul (x : Ω) (P : Ω → Prop) : IsClosed {g : Γ | P (g • x)} :=
  isOpen_compl_iff.mp (isLocallyConstant_smul x {y : Ω | ¬P y})

/-- Let `Γ` act as the Galois group of `Ω / K`, `Γ'` as that of `Ω' / L`, and let `j : Ω → Ω'` be a
ring homomorphism. A map `φ : Γ' → Γ` with `j (φ g • x) = g • j x` for all `g` and `x` is
continuous. -/
lemma continuous_of_equivariant_emb [IsProGalois Γ' L Ω'] {φ : Γ' → Γ}
    (hφ : ∀ (g : Γ') (x : Ω), j (φ g • x) = g • j x) : Continuous φ :=
  have := G.faithful
  TauCeti.continuous_of_smul_eq_smul_of_isOpen_stabilizer G.isOpen_stabilizer j.injective
    (fun x ↦ (inferInstance : IsProGalois Γ' L Ω').isOpen_stabilizer (j x)) hφ

variable (Γ Γ')

/-- Every `K`-automorphism of `Ω` is given by an element of `Γ`. -/
lemma toAlgAut_surjective : Surjective (toAlgAut Γ K Ω) :=
  TauCeti.IsProfiniteGaloisGroup.toAlgAut_surjective Γ K Ω

/-- The action of a profinite Galois group identifies it with the automorphism group
equipped with the Krull topology. -/
noncomputable def proGaloisEquiv : Γ ≃ₜ* Gal(Ω/K) :=
  TauCeti.IsProfiniteGaloisGroup.continuousMulEquivAlgEquiv Γ K Ω

/-- Under `proGaloisEquiv`, evaluating an automorphism is the original group action. -/
lemma proGaloisEquiv_apply (g : Γ) (x : Ω) :
    proGaloisEquiv (K := K) Γ g x = g • x := by
  rw [proGaloisEquiv, TauCeti.IsProfiniteGaloisGroup.continuousMulEquivAlgEquiv_apply]
  rfl

/-- The units of `K` are exactly the `Γ`-invariant units of `Ω`. -/
lemma DiscreteUnits.ofBase_bijective : Bijective (ofBase Γ Ω (K := K)) := by
  refine ⟨coind_injective _ (map_injective (algebraMap K Ω).injective), fun x ↦ ?_⟩
  -- An invariant unit of `Ω` comes from a nonzero element of `K`.
  have h_fixed (g : Γ) : g • ((x.val.toMul : Ωˣ) : Ω) = (x.val.toMul : Ωˣ) :=
    congrArg (fun v : DiscreteUnits Ω ↦ (v.toMul : Ω)) (x.property g)
  obtain ⟨y, hy⟩ : ∃ y : K, algebraMap K Ω y = (x.val.toMul : Ωˣ) :=
    G.isInvariant.isInvariant _ h_fixed
  exact ⟨mk0 y (by grind [ne_zero]), val_injective (ext hy)⟩

/-- Two ring homomorphisms `j, j' : Ω → Ω'` that agree on `K` differ by an element of `Γ`:
`j (g • x) = j' x` for some `g` and all `x`. -/
lemma exists_apply_smul_eq_of_comp_algebraMap_eq (j' : Ω →+* Ω')
    (h_agree : j.comp (algebraMap K Ω) = j'.comp (algebraMap K Ω)) :
    ∃ g : Γ, ∀ x : Ω, j (g • x) = j' x :=
  TauCeti.IsProfiniteGaloisGroup.exists_apply_smul_eq_of_comp_algebraMap_eq (K := K) j j' h_agree

/-! ### Restriction maps -/

/-- Let `Γ` act as the Galois group of `Ω / K`, `Γ'` as that of `Ω' / L`, and let `j : Ω → Ω'` be a
ring homomorphism such that every element of `Γ'` fixes the image under `j` of each element of `K`.
Then there is a continuous homomorphism `φ : Γ' → Γ` with `j (φ g • x) = g • j x` for all `g` and
`x`. -/
lemma exists_galois_restrict [IsProGalois Γ' L Ω']
    (h_fix : ∀ (g : Γ') (x : K), g • j (algebraMap K Ω x) = j (algebraMap K Ω x)) :
    ∃ φ : Γ' →ₜ* Γ, ∀ (g : Γ') (x : Ω), j (φ g • x) = g • j x :=
  (TauCeti.IsProfiniteGaloisGroup.existsUnique_continuousMonoidHom_apply_smul_eq (Γ := Γ) (K := K) j
    (fun x ↦ (inferInstance : IsProGalois Γ' L Ω').isOpen_stabilizer (j x)) h_fix).exists

variable {Γ Γ'} [Algebra K L] [Algebra L Ω] [MulSemiringAction Γ' Ω] [IsScalarTower K L Ω]
  [J : IsProGalois Γ' L Ω] (φ : Γ' →* Γ)

section ActionCompatible

variable (hφ : ∀ (g : Γ') (x : Ω), φ g • x = g • x)
include hφ

include J in
omit [Algebra K L] [IsScalarTower K L Ω] in
/-- For `K ⊆ Ω`, `L ⊆ Ω` with profinite Galois groups `Γ` of `Ω / K` (`G`) and `Γ'` of `Ω / L`
(`J`), a homomorphism `φ: Γ' →* Γ` with `φ g • x = g • x` for all `g` and `x` (such as
`AlgEquiv.restrictScalarsHom`) is a closed embedding. -/
lemma isClosedEmbedding_of_smul_eq_smul : IsClosedEmbedding φ :=
  have := G.faithful
  have := J.faithful
  TauCeti.isClosedEmbedding_of_smul_eq_smul_of_isOpen_stabilizer G.isOpen_stabilizer
    J.isOpen_stabilizer φ hφ

omit [Algebra K L] [IsScalarTower K L Ω] in
/-- For `K ⊆ Ω`, `L ⊆ Ω` with Galois groups `Γ` of `Ω / K` and `Γ'` of `Ω / L`, the range of a
homomorphism `φ: Γ' →* Γ` with `φ g • x = g • x` for all `g` and `x` is the subgroup of `Γ` fixing
`L` pointwise. -/
lemma range_eq_fixingSubgroup_of_smul_eq_smul :
    φ.range = fixingSubgroup Γ (Set.range (algebraMap L Ω)) :=
  have := G.faithful
  TauCeti.IsProfiniteGaloisGroup.range_eq_fixingSubgroup_of_smul_eq_smul (L := L) φ hφ

/-- For `K ⊆ L ⊆ Ω` with Galois groups `Γ` of `Ω / K` and `Γ'` of `Ω / L`, the range of a
homomorphism `φ : Γ' →* Γ` with `φ g • x = g • x` for all `g` and `x` has index `[L : K]` in `Γ`
(both sides are `0` if the degree is infinite). -/
lemma index_range_eq_finrank_of_smul_eq_smul : φ.range.index = finrank K L :=
  TauCeti.IsProfiniteGaloisGroup.index_range_eq_finrank_of_smul_eq_smul (K := K) (L := L) φ hφ

end ActionCompatible

/-- Restriction to a smaller base field. For `K ⊆ L ⊆ Ω` with Galois groups `Γ` of `Ω / K` and `Γ'`
of `Ω / L`, a homomorphism `φ : Γ' →* Γ` compatible with the actions on `Ω` is (a) a closed
embedding, (b) onto the subgroup fixing `L`, (c) whose index is `[L : K]` (both sides are `0` if the
degree is infinite). -/
lemma isClosedEmbedding_galois_restrict (hφ : ∀ (g : Γ') (x : Ω), φ g • x = g • x := by tauto) :
    IsClosedEmbedding φ ∧
    φ.range = fixingSubgroup Γ (Set.range (algebraMap L Ω)) ∧
    φ.range.index = finrank K L :=
  ⟨isClosedEmbedding_of_smul_eq_smul φ hφ, range_eq_fixingSubgroup_of_smul_eq_smul φ hφ,
    index_range_eq_finrank_of_smul_eq_smul φ hφ⟩

/-- For `K ⊆ L ⊆ Ω` with `L / K` finite and Galois groups `Γ` of `Ω / K` and `Γ'` of `Ω / L`, a
homomorphism `φ : Γ' →* Γ` with `φ g • x = g • x` for all `g` and `x` is an open embedding. -/
lemma isOpenEmbedding_galois_restrict (hφ : ∀ (g : Γ') (x : Ω), φ g • x = g • x)
    [Module.Finite K L] : IsOpenEmbedding φ :=
  TauCeti.IsProfiniteGaloisGroup.isOpenEmbedding_of_smul_eq_smul K L φ hφ

/-! ### The Galois correspondence -/

/-- Galois correspondence: the fixed field of the subgroup of `Γ` fixing an intermediate field `L`
of `Ω / K` pointwise is `L`. -/
lemma fixedFieldOf_fixingSubgroup (L : IntermediateField K Ω) :
    fixedFieldOf (fixingSubgroup Γ (L : Set Ω)) = L :=
  TauCeti.IsProfiniteGaloisGroup.fixedPoints_fixingSubgroup L

/-- Let Γ act as the Galois group of Ω/K, and K ⊆ L ⊆ Ω. A subgroup V of Γ that acts as the
Galois group of Ω/L is the subgroup fixing L pointwise, and its index is [L : K] (both read as 0 if
infinite). -/
lemma eq_fixingSubgroup_of_isProGalois {V : Subgroup Γ} [J : IsProGalois V L Ω] :
    V = fixingSubgroup Γ (Set.range (algebraMap L Ω)) ∧ V.index = finrank K L := by
  obtain ⟨-, h_range, h_index⟩ :=
    isClosedEmbedding_galois_restrict (K := K) (L := L) V.subtype fun _ _ ↦ rfl
  rw [V.range_subtype] at h_range h_index
  exact ⟨h_range, h_index⟩

/-- Galois correspondence: the subgroup of `Γ` fixing the fixed field of a closed subgroup `H`
pointwise is `H`. -/
lemma fixingSubgroup_fixedFieldOf : fixingSubgroup Γ (fixedFieldOf H : Set Ω) = H :=
  TauCeti.IsProfiniteGaloisGroup.fixingSubgroup_fixedPoints (K := K) H

/-- The fixed field of a closed subgroup `H` has degree the index of `H` (`0` if infinite). -/
lemma finrank_fixedFieldOf : finrank K (fixedFieldOf H) = H.index :=
  TauCeti.IsProfiniteGaloisGroup.finrank_fixedPoints (K := K) H

/-- The fixed field of an open subgroup is finite over `K`. -/
instance finiteDimensional_fixedFieldOf : FiniteDimensional K (fixedFieldOf U) :=
  TauCeti.IsProfiniteGaloisGroup.finiteDimensional_fixedPoints (K := K) U out

/-- The fixed field of an open subgroup, over a number field `K`, is a number field. -/
instance [NumberField K] : NumberField (fixedFieldOf U) := .of_module_finite K _

end New
