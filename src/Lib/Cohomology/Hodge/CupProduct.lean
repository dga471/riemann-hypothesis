module

public import Lib.Cohomology.Etale.BijectiveComparisons -- shake: keep (instance attribute)
public import TauCeti.Algebra.Category.Grp.FunctorTensor
public import TauCeti.Algebra.Homology.Ext.Total
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.ExternalProduct
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Total.ExternalProduct

/-!
# Pointwise tensor product of functors, total Ext with Yoneda composition, external products

Adapter onto TauCeti's `CategoryTheory.objectwiseTensor`, `CategoryTheory.Abelian.TotalExt`,
`CategoryTheory.Abelian.Ext.externalProduct`, and `CategoryTheory.Abelian.TotalExt.externalProduct`.
-/

@[expose] public section

noncomputable section

namespace New.Variety

open CategoryTheory Abelian Ext TensorProduct Functor DirectSum Function H LongExactSeq

variable {C C' : Type 1} [Category C] [Category C'] {M N N' F F' G G' : AbFunctor C} {a b e n : ℕ}
  {A : Type _} [Category A] (Φ Ψ : AbFunctor C ⥤ AbFunctor C') [IsExactFunctor Φ] [IsExactFunctor Ψ]
  {f : N ⟶ F} {R : Type*} [Ring R] [CoeffAction R F] {S : ShortComplex (AbFunctor C)}

/-! ### The pointwise tensor product and flat functors -/

@[ext high]
lemma addCommGrp_tensor_hom_ext {A B X : Ab} {f g : .of (A ⊗[ℤ] B) ⟶ X}
    (h : ∀ (a : A) (b : B), f (a ⊗ₜ b) = g (a ⊗ₜ b)) :
    f = g :=
  AddCommGrpCat.hom_ext (AddMonoidHom.toIntLinearMap_injective (ext' h))

/-- For homomorphisms f: A → A' and g: B → B' of abelian groups, the homomorphism f ⊗ g: A ⊗ B →
A' ⊗ B' of tensor products over ℤ. -/
abbrev abTensorMap {A B A' B' : Ab} (f : A ⟶ A') (g : B ⟶ B') :
    AddCommGrpCat.of (A ⊗[ℤ] B) ⟶ AddCommGrpCat.of (A' ⊗[ℤ] B') :=
  AddCommGrpCat.ofHom (TensorProduct.map f.hom.toIntLinearMap g.hom.toIntLinearMap).toAddMonoidHom

/-- The pointwise tensor product over ℤ of two functors from C to abelian groups, as a
bifunctor. -/
def abTensor : AbFunctor C ⥤ AbFunctor C ⥤ AbFunctor C :=
  curryObj
    { obj p :=
        { obj c := AddCommGrpCat.of (p.1.obj c ⊗[ℤ] p.2.obj c)
          map f := abTensorMap (p.1.map f) (p.2.map f) }
      map f := { app c := abTensorMap (f.1.app c) (f.2.app c) }
      map_id _ := by
        ext
        rfl
      map_comp _ _ := by
        ext
        rfl }

/-- Two maps out of a pointwise tensor product `F ⊗ G` are equal if at each object `c` they agree
on the pure tensors `a ⊗ b`. -/
lemma abTensor_hom_ext {f g : abTensor F G ⟶ G'}
    (h_tmul : ∀ (c : C) (a : F.obj c) (b : G.obj c), f c (a ⊗ₜ b) = g c (a ⊗ₜ b)) : f = g :=
  objectwiseTensor.hom_ext h_tmul

/-- Every value F(c) of the functor F from C to abelian groups is a flat ℤ-module. -/
class HasFlatValues (F : AbFunctor C) where
  /-- Each value of `F` is a flat `ℤ`-module. -/
  flat (c : C) : Module.Flat ℤ (F.obj c)

private lemma HasFlatValues.toFunctor [HasFlatValues F] : F.HasFlatValues :=
  ⟨HasFlatValues.flat⟩

instance (φ : C' ⥤ C) [HasFlatValues F] : HasFlatValues (C := C') (φ ⋙ F) :=
  ⟨fun c ↦ HasFlatValues.flat (φ.obj c)⟩

instance : (abTensor F).Additive :=
  inferInstanceAs ((objectwiseTensor C).obj F).Additive

instance : (abTensor.flip F).Additive :=
  inferInstanceAs ((objectwiseTensor C).flip.obj F).Additive

instance [HasFlatValues F] : IsExactFunctor (abTensor F) := by
  have := HasFlatValues.toFunctor (F := F)
  change IsExactFunctor ((objectwiseTensor C).obj F)
  exact ⟨⟩

instance [HasFlatValues F] : IsExactFunctor (abTensor.flip F) := by
  have := HasFlatValues.toFunctor (F := F)
  change IsExactFunctor ((objectwiseTensor C).flip.obj F)
  exact ⟨⟩

/-! ### Total cohomology and the Yoneda product -/

/-- The zero class of `Ext^a(N, F)`, as a named constant for `New.Variety.addCommGroupH`. -/
@[reducible]
def H.zero : H N F a := 0

/-- The sum `x + y` of two classes in `Ext^a(N, F)`, as a named constant for
`New.Variety.addCommGroupH`. -/
@[reducible]
def H.add (x y : H N F a) : H N F a := x + y

/-- The negative `-x` of a class in `Ext^a(N, F)`, as a named constant for
`New.Variety.addCommGroupH`. -/
@[reducible]
def H.neg (x : H N F a) : H N F a := -x

/-- The difference `x - y` of two classes in `Ext^a(N, F)`, as a named constant for
`New.Variety.addCommGroupH`. -/
@[reducible]
def H.sub (x y : H N F a) : H N F a := x - y

/-- The multiple `k • x` of a class in `Ext^a(N, F)` by a natural number, as a named constant for
`New.Variety.addCommGroupH`. -/
@[reducible]
def H.nsmul (k : ℕ) (x : H N F a) : H N F a := k • x

/-- The multiple `k • x` of a class in `Ext^a(N, F)` by an integer, as a named constant for
`New.Variety.addCommGroupH`. -/
@[reducible]
def H.zsmul (k : ℤ) (x : H N F a) : H N F a := k • x

/-- The abelian group structure of `Ext^a(N, F)`, equal to Mathlib's by definition. -/
instance addCommGroupH : AddCommGroup (H N F a) :=
  { Ext.instAddCommGroup with
    zero := .zero, add := .add, neg := .neg, sub := .sub, nsmul := .nsmul, zsmul := .zsmul }

/-- The total Ext group, the direct sum of the Ext^n(N,F) over all n ≥ 0. -/
abbrev TotalH (N F : AbFunctor C) : Type 2 := DirectSum ℕ (H (C := C) N F)

/-- The biadditive map from total `Ext(M, N)` and total `Ext(N, F)` to total `Ext(M, F)` that
extends the Yoneda composition of homogeneous classes. -/
@[irreducible]
def TotalH.comp : TotalH M N →+ TotalH N F →+ TotalH M F :=
  (@exists_eq (TotalH M N →+ TotalH N F →+ TotalH M F) TotalExt.comp).choose

private lemma TotalH.comp_eq :
    (comp : TotalH M N →+ TotalH N F →+ TotalH M F) = TotalExt.comp := by
  unfold comp
  exact exists_eq.choose_spec

/-- `comp` is the biadditive extension to the direct sums of the Yoneda compositions
`Ext^a(M, N) × Ext^b(N, F) → Ext^(a + b)(M, F)`. -/
lemma TotalH.comp_def :
    (comp : TotalH M N →+ TotalH N F →+ TotalH M F) =
      toAddMonoid fun a : ℕ ↦ (toAddMonoid fun b : ℕ ↦
        ((bilinearComp M N F a b (a + b) rfl).compr₂
          (DirectSum.of (H M F) (a + b))).flip).flip := by
  refine DirectSum.addHom_ext fun a x ↦ DirectSum.addHom_ext fun b y ↦ ?_
  rw [comp_eq]
  simp

/-- On homogeneous classes `comp` is the Yoneda composition. -/
@[local simp]
lemma TotalH.comp_of (x : H M N a) (y : H N F b) (h : a + b = n) :
    comp (DirectSum.of (H M N) a x) (DirectSum.of (H N F) b y) =
      DirectSum.of (H M F) n (x.comp y h) := by
  rw [comp_eq]
  exact TotalExt.comp_of_of x y h

/-- A class x in Ext^n(N,F), as the element of the total group ⊕_m Ext^m(N,F) concentrated in
degree n. -/
abbrev _root_.CategoryTheory.Abelian.Ext.toTotalH (x : H N F n) : TotalH N F :=
  DirectSum.of (H N F) n x

namespace TotalH

/-- For an exact functor `Φ`, the additive map from total `Ext(N, F)` to total `Ext(Φ N, Φ F)`
obtained by applying `Φ` in each degree. -/
@[irreducible, elab_without_expected_type]
def map : TotalH N F →+ TotalH (Φ.obj N) (Φ.obj F) :=
  (@exists_eq (TotalH N F →+ TotalH (Φ N) (Φ F)) (TotalExt.map Φ)).choose

private lemma map_eq :
    map Φ = (TotalExt.map Φ : TotalH N F →+ TotalH (Φ.obj N) (Φ.obj F)) := by
  unfold map
  exact exists_eq.choose_spec

/-- `map Φ` is the direct sum of the maps induced by `Φ` on `Ext` in each degree. -/
@[local simp]
lemma map_def :
    map Φ =
      (DirectSum.map (Φ.mapExtAddHom N F) : TotalH N F →+ TotalH (Φ.obj N) (Φ.obj F)) := by
  refine DirectSum.addHom_ext fun a x ↦ ?_
  rw [map_eq]
  simp

lemma map_map (Θ : (C' ⥤ Ab) ⥤ AbFunctor A) [IsExactFunctor (C' := A) Θ] (x : TotalH N F) :
    map Θ (map Φ x) = map (Φ ⋙ Θ) x := by
  rw [map_eq, map_eq, map_eq]
  exact TotalExt.map_map Φ Θ x

/-- For an exact functor Φ and u in total Ext(ΦF,K), the additive map x ↦ Φx·u (Yoneda product)
from total Ext(N,F) to total Ext(ΦN,K). -/
def mapThenComp {K : AbFunctor C'} (u : TotalH (Φ F) K) : TotalH N F →+ TotalH (Φ.obj N) K :=
  (comp.flip u).comp (map (N := N) Φ)

variable {Φ Ψ} {x : TotalH M N} (r : R) (y : TotalH N F)

/-- Associativity of the Yoneda product on `TotalH`. -/
lemma comp_assoc (y : TotalH N F) (z : TotalH F G) : comp (comp x y) z = comp x (comp y z) := by
  simp only [comp_eq]
  exact TotalExt.comp_assoc x y z

/-- A morphism f: N → F as a degree-zero element of total Ext(N,F). -/
abbrev homClass (f : N ⟶ F) : TotalH N F := DirectSum.of (H N F) 0 (mk₀ f)

/-- For f: N → F, the additive map from total Ext(F,G) to total Ext(N,G) given by precomposition
with f. -/
abbrev pullbackAlong (f : N ⟶ F) : TotalH F G →+ TotalH N G := comp (homClass f)

/-- On a homogeneous class `map Φ` is the image of the class under `Φ`. -/
@[simp]
lemma map_of (x : H N F a) :
    map Φ (DirectSum.of (H N F) a x) =
      DirectSum.of (H (Φ.obj N) (Φ.obj F)) a (x.mapExactFunctor Φ) := by
  rw [map_eq]
  exact TotalExt.map_of Φ x

lemma map_homClass : map Φ (homClass f) = homClass (Φ.map f) := by
  rw [map_eq]
  exact TotalExt.map_mk₀ Φ f

/-- Compatibility of an exact functor `Φ` with Yoneda composition on `TotalH`. -/
lemma map_comp : map Φ (comp x y) = comp (map Φ x) (map Φ y) := by
  simp only [map_eq, comp_eq]
  exact TotalExt.map_comp Φ x y

/-- An exact functor commutes with the pull-back along a morphism `f`. -/
lemma map_pullbackAlong {f : G ⟶ M} :
    map Φ (pullbackAlong f x) = pullbackAlong (Φ.map f) (map Φ x) := by
  rw [map_comp, map_homClass]

/-- The class of a composite `f ≫ g` is the Yoneda product of the classes. -/
lemma homClass_comp (g : F ⟶ G) : homClass (f ≫ g) = comp (F := G) (homClass f) (homClass g) := by
  rw [comp_eq]
  exact (TotalExt.mk₀_comp_mk₀ f g).symm

/-- An exact functor sends the extension class of a short exact sequence `S` to the extension class
of the image sequence. -/
lemma map_extClass {S : ShortComplex (AbFunctor C)} (h : S.ShortExact) :
    map Φ h.extClass.toTotalH = (h.map_of_exact Φ).extClass.toTotalH := by
  simp [mapExactFunctor_extClass]

/-- Pulling a homogeneous class back along `f` is `New.Variety.H.map` in its degree. -/
lemma pullbackAlong_of (x : H F G n) :
    pullbackAlong f (DirectSum.of (H F G) n x) = DirectSum.of (H N G) n (H.map G f n x) := by
  simp [H.map]

/-- Composing a homogeneous class with the class of `f` is the push-forward along `f` in its
degree. -/
lemma of_comp_homClass (x : H M N n) :
    comp (DirectSum.of (H M N) n x) (homClass f) = DirectSum.of (H M F) n (push M f n x) := by
  simp [push]

@[simp]
lemma comp_id : comp x (homClass (𝟙 N)) = x := by
  rw [comp_eq]
  exact TotalExt.comp_mk₀_id x

/-- Pulling back along `f` is `New.Variety.H.map` in every degree. -/
lemma pullbackAlong_eq_map : pullbackAlong f = DirectSum.map (H.map G f) := by
  dsimp only [pullbackAlong]
  rw [comp_eq]
  exact AddMonoidHom.ext (TotalExt.mk₀_comp f)

/-- Identity law for `pullbackAlong` on `TotalH`. -/
lemma pullbackAlong_id : pullbackAlong (𝟙 M) x = x := by
  dsimp only [pullbackAlong]
  rw [comp_eq]
  exact TotalExt.mk₀_id_comp x

lemma map_id : map (𝟭 (AbFunctor C)) x = x := by
  rw [map_eq]
  exact TotalExt.map_id x

/-- For a natural transformation `η : Φ ⟶ Ψ` of exact functors, pushing `Φ x` along `η F` equals
pulling `Ψ x` back along `η N`. -/
lemma naturality (η : Φ ⟶ Ψ) (x : TotalH N F) :
    comp (map Φ x) (homClass (η F)) = pullbackAlong (η N) (map Ψ x) := by
  dsimp only [pullbackAlong]
  simp only [comp_eq, map_eq]
  exact TotalExt.comp_map_mk₀ Φ η x

/-- The action of a scalar `r` of `R` on the coefficients `F` is the product with the class of its
action map. -/
lemma smul_eq_comp : r • y = comp y (homClass (End.asHom (CoeffAction.act r))) := by
  induction y using DirectSum.induction_on with
  | zero => simp
  | add y y' hy hy' => simp_all
  | of a y => simp [← of_smul, smul_eq_push, push]

/-- The Yoneda product is linear in the second factor over the scalars acting on `F`. -/
lemma comp_smul : comp x (r • y) = r • comp x y := by simp [smul_eq_comp, comp_assoc]

variable {y}

/-! ### Reassociated forms -/

/-- Associativity, with the product `comp x y` given by an equation `h`. -/
lemma comp_assoc_of_eq {z : TotalH M F} (h : comp x y = z) (u : TotalH F G) :
    comp x (comp y u) = comp (F := G) z u := by
  rw [← h, comp_assoc]

/-- Pulling back along `g` and then along `f` is pulling back along `f ≫ g`. -/
lemma pullbackAlong_pullbackAlong (g : F ⟶ G) (u : TotalH G G') :
    pullbackAlong f (pullbackAlong g u) = pullbackAlong (f ≫ g) u := by
  dsimp only [pullbackAlong]
  rw [← comp_assoc, ← homClass_comp]

variable (Φ) in
/-- An exact functor Φ respects Yoneda products: Φ(x·y)·u = Φx·(Φy·u) in total Ext. -/
lemma map_comp_assoc {K : AbFunctor C'} (u : TotalH (Φ.obj F) K) :
    comp (map Φ (comp x y)) u = comp (map Φ x) (comp (map Φ y) u) := by
  rw [map_comp, comp_assoc]

/-- `New.Variety.TotalH.mapThenComp` of a product `comp x y`, with `map Φ x` given by an
equation `h`. -/
lemma mapThenComp_comp {K : AbFunctor C'} {z : TotalH (Φ.obj M) (Φ.obj N)} {u : TotalH (Φ.obj F) K}
    (h : map Φ x = z) :
    mapThenComp Φ u (comp x y) = comp z (mapThenComp Φ u y) := by
  subst h
  exact map_comp_assoc Φ u

/-- If `comp x y = comp z w`, then the same holds after a product with any `u` on the right. -/
lemma comp_assoc_of_sq {z : TotalH M N'} {w : TotalH N' F} (h : comp x y = comp (N := N') z w)
    (u : TotalH F G) :
    comp x (comp y u) = comp z (comp w u) := by
  simp [comp_assoc_of_eq, h]

/-! ### The exact triangle and representable functors -/

/-- Exactness on total classes is tested degree by degree. -/
lemma exact_precomp {ξ : H M N e} {ζ : H G M b}
    (h_ker : ∀ {n : ℕ} {y : H M F n}, (∀ (m : ℕ) (hm : b + n = m), ζ.comp (c := m) y hm = 0) →
      y = 0 ∨ ∃ (a : ℕ) (ha : e + a = n) (x : Abelian.Ext N F a), ξ.comp (b := a) x ha = y)
    (h_comp : ζ.comp ξ rfl = 0) :
    Exact (comp (F := F) ξ.toTotalH) (comp ζ.toTotalH) := by
  simp only [comp_eq]
  exact TotalExt.exact_comp_of_of h_comp fun n m hm y hy ↦
    h_ker fun m' hm' ↦ by subst hm hm'; exact hy

/-- The long exact sequence of a short exact sequence `S` in the first variable, as an exact
triangle of total groups. -/
lemma exact_triangle (h : S.ShortExact) (F : AbFunctor C) :
    Exact (pullbackAlong (G := F) S.g) (pullbackAlong S.f) ∧
    Exact (pullbackAlong (G := F) S.f) (comp h.extClass.toTotalH) ∧
    Exact (comp (F := F) h.extClass.toTotalH) (pullbackAlong S.g) := by
  dsimp only [pullbackAlong]
  simp only [comp_eq]
  exact TotalExt.exact_triangle h F

/-- The cohomology Ext(`freeAb (reprBy c)`, G) of the free abelian functor ℤ[Hom(c, −)] on a
representable functor is concentrated in degree zero. -/
lemma bijective_directSum_of_zero_reprBy (G : AbFunctor C) (c : C) :
    Bijective (DirectSum.of (H (freeAb (reprBy c)) G) 0) :=
  ⟨of_injective 0, fun x ↦ ⟨x 0, ext fun
    | 0 => rfl
    | _ + 1 => by subsingleton⟩⟩

/-- The Yoneda isomorphism from G(c) to the total Ext(ℤ[h_c], G), which is concentrated in
degree 0. -/
def sectionEquiv (G : AbFunctor C) (c : C) : G c ≃+ TotalH (freeAb (reprBy c)) G :=
  (homReprEquiv c G).symm.trans
    ((addEquiv₀ (C := AbFunctor C)).symm.trans
      (AddEquiv.ofBijective _ (bijective_directSum_of_zero_reprBy G c)))

end TotalH

/-- A cohomological equivalence `f` gives a bijection on total cohomology with coefficients in
`G`. -/
lemma IsCohomEquiv.bijective_pullbackAlong (h : IsCohomEquiv G f) :
    Bijective (TotalH.pullbackAlong (G := G) f) := by
  rw [TotalH.pullbackAlong_eq_map]
  exact (congrAddEquiv fun n ↦ .ofBijective _ (h n)).bijective

variable [HasFlatValues M] [HasFlatValues G] (x : TotalH M F) (y : TotalH N G) [HasFlatValues G']

/-! ### External products -/

/-- For x in total Ext(M,F), y in total Ext(N,G), with M, G of flat values, the Yoneda composite
of M ⊗ y and x ⊗ G in total Ext(M ⊗ N, F ⊗ G). -/
def TotalH.cup : TotalH ((abTensor.obj M).obj N) ((abTensor.obj F).obj G) :=
  (y.map (abTensor M)).comp (F := abTensor F G) (x.map (abTensor.flip G))

private lemma TotalH.cup_eq [M.HasFlatValues] [G.HasFlatValues] :
    cup x y = TotalExt.externalProduct x y := by
  rw [cup, comp_eq, map_eq, map_eq, TotalExt.externalProduct_apply]
  rfl

/-- Pushing the first factor along `β` pushes the external product along `β ⊗ G`. -/
lemma TotalH.cup_comp_homClass_left (β : F ⟶ F') :
    cup (comp x (homClass (F := F') β)) y = comp (cup x y) (homClass (abTensor.map β G)) := by
  have := HasFlatValues.toFunctor (F := M)
  have := HasFlatValues.toFunctor (F := G)
  simp only [cup_eq, comp_eq]
  exact TotalExt.externalProduct_comp_mk₀_left β x y

/-- Pushing the second factor along `γ` pushes the external product along `F ⊗ γ`. -/
lemma TotalH.cup_comp_homClass_right (γ : G ⟶ G') :
    cup x (comp y (homClass (F := G') γ)) = comp (cup x y) (homClass ((abTensor F).map γ)) := by
  have := HasFlatValues.toFunctor (F := M)
  have := HasFlatValues.toFunctor (F := G)
  have := HasFlatValues.toFunctor (F := G')
  simp only [cup_eq, comp_eq]
  exact TotalExt.externalProduct_comp_mk₀_right γ x y

variable {K : AbFunctor C} (μ : abTensor F G ⟶ K) (x : H M F a) (y : H N G b)

/-- For x in Ext^a(M,F), y in Ext^b(N,G), M and G of flat values, the product in Ext^{a+b}(M ⊗
N, K): their external product pushed along μ: F ⊗ G → K. -/
@[elab_without_expected_type]
def cup (h : b + a = n) : H ((abTensor.obj M).obj N) K n :=
  push ((abTensor.obj M).obj N) μ n
    ((y.mapExactFunctor (abTensor M)).comp (x.mapExactFunctor (abTensor.flip G)) h)

private lemma cup_eq_externalProduct [M.HasFlatValues] [G.HasFlatValues] (h : b + a = n) :
    cup μ x y h = Ext.externalProduct μ x y ((add_comm a b).trans h) :=
  (Ext.externalProduct_def (μ : ((objectwiseTensor C).obj F).obj G ⟶ K) x y
    ((add_comm a b).trans h)).symm

/-- On homogeneous classes, the external product of total classes followed by `μ` is
`New.Variety.cup`. -/
lemma TotalH.cup_of (h : b + a = n) :
    comp (cup (DirectSum.of (H M F) a x) (DirectSum.of (H N G) b y)) (homClass μ) =
      DirectSum.of (H ((abTensor.obj M).obj N) K) n (Variety.cup μ x y h) := by
  have := HasFlatValues.toFunctor (F := M)
  have := HasFlatValues.toFunctor (F := G)
  rw [comp_eq, cup_eq, cup_eq_externalProduct]
  exact TotalExt.externalProduct_of_of_comp_mk₀ μ x y ((add_comm a b).trans h)

/-- The product `New.Variety.cup` is natural in both spaces. -/
lemma cup_map {M' : AbFunctor C} [HasFlatValues M'] (hn : b + a = n) (α : M' ⟶ M) (β : N' ⟶ N)
    {L : AbFunctor C} {γ : L ⟶ (abTensor.obj M).obj N} {γ' : L ⟶ (abTensor.obj M').obj N'}
    (h : γ' ≫ (abTensor.map α).app N' ≫ (abTensor.obj M).map β = γ) :
    H.map K γ n (cup μ x y hn) =
      H.map K γ' n (cup μ (H.map F α a x) (H.map G β b y) hn) := by
  have := HasFlatValues.toFunctor (F := M)
  have := HasFlatValues.toFunctor (F := M')
  have := HasFlatValues.toFunctor (F := G)
  simp only [cup_eq_externalProduct]
  exact Ext.mk₀_comp_externalProduct μ x y ((add_comm a b).trans hn) α β h

variable {F' : AbFunctor C'} {c : Comparison F F'}

/-- Let y be the pull-back of a class x along a comparison c = (ψ, β) and A: N' → N∘ψ. Let φ be an
endofunctor of C', with s: F' → F'∘φ and α: N' → N'∘φ. If σ: ψ → ψ∘φ satisfies βφ∘Fσ = s∘β and
Aφ∘α = Nσ∘A, then restricting y along φ and pulling back along α gives the push-forward s_*y in
total Ext. -/
lemma TotalH.pull_twist {N : C ⥤ AddCommGrpCat} {N' : AbFunctor C'} {φ : C' ⥤ C'} {x : H N F n}
    {y : H N' F' n} {A : N' ⟶ c.functor ⋙ N} {s : F' ⟶ φ ⋙ F'} (h : y = c.pull A n x)
      (σ : c.functor ⟶ φ ⋙ c.functor)
    (α : N' ⟶ φ ⋙ N') (h_coeff : whiskerRight σ F ≫ φ.whiskerLeft c.coeffHom = c.coeffHom ≫ s)
    (h_space : α ≫ φ.whiskerLeft A = A ≫ whiskerRight σ N) :
    pullbackAlong α (map (restrictAlong φ) y.toTotalH) = comp y.toTotalH (homClass s) := by
  subst h
  have key : Comparison.pull ⟨φ, 𝟙 (φ ⋙ F')⟩ α n (c.pull A n x) = push N' s n (c.pull A n x) :=
    calc Comparison.pull ⟨φ, 𝟙 (φ ⋙ F')⟩ α n (c.pull A n x)
        = Comparison.pull ⟨φ ⋙ c.functor, φ.whiskerLeft c.coeffHom⟩ (α ≫ φ.whiskerLeft A) n
            x := by
          rw [Comparison.pull_trans]
          exact congrArg (fun β ↦ Comparison.pull ⟨φ ⋙ c.functor, β⟩ (α ≫ φ.whiskerLeft A) n x)
            (Category.comp_id _)
      _ = Comparison.pull ⟨c.functor, c.coeffHom ≫ s⟩ A n x := by
          rw [h_space, ← Comparison.pull_whiskerRight, h_coeff]
      _ = push N' s n (c.pull A n x) :=
          (congrArg _ (Ext.comp_mk₀_id x)).symm.trans (c.pull_push _ (𝟙 F) s (by simp) A x)
  rw [map_of]
  dsimp only [whiskeringLeft_obj_obj]
  rw [pullbackAlong_of, of_comp_homClass, ← key]
  exact congrArg (DirectSum.of _ n) (congrArg (H.map _ α n) (Ext.comp_mk₀_id _)).symm

/-- For `x` in Ext^b(N ∘ Θ, F), pulling back along `c` and `η` commutes in total Ext with composing
by `ξ` in Ext^a(N', N) on `A`, restricted along `Θ` before and along `Θ'` after the pull-back. -/
lemma Comparison.pull_comp_restrictAlong {N N' : AbFunctor A} {Θ : C ⥤ A} {Θ' : C' ⥤ A}
    {η : Θ' ⟶ c.functor ⋙ Θ} (ξ : H N' N a) (x : H ((restrictAlong Θ).obj N) F b) (h : a + b = n) :
    TotalH.comp (ξ.mapExactFunctor (restrictAlong Θ')).toTotalH
        (c.pull (whiskerRight η N) b x).toTotalH =
      (c.pull (whiskerRight η N') n ((ξ.mapExactFunctor (restrictAlong Θ)).comp x h)).toTotalH := by
  let pushRestrict := push (c.functor ⋙ Θ ⋙ N) c.coeffHom b
    (x.mapExactFunctor (C := AbFunctor C) (D := AbFunctor C') (restrictAlong c.functor))
  have h_total :
      ((push _ (whiskerRight η N) a (ξ.mapExactFunctor (restrictAlong Θ'))).comp
        pushRestrict h).toTotalH =
      ((H.map _ (whiskerRight η N') a (ξ.mapExactFunctor (restrictAlong (c.functor ⋙ Θ)))).comp
        pushRestrict h).toTotalH :=
    congrArg (fun (z : H (Θ' ⋙ N') ((c.functor ⋙ Θ) ⋙ N) a) ↦ (z.comp _ h).toTotalH)
      (mapExactFunctor_naturality ((whiskeringLeft C' A AddCommGrpCat).map η) ξ)
  simpa [h, pull, H.map, H.push, mapExtAddHom, mapExactFunctor_comp,
    mapExactFunctor_mapExactFunctor, Ext.comp_assoc, pushRestrict] using! h_total

private lemma Comparison.pull_eq_extComparison {N : AbFunctor C} {N' : AbFunctor C'}
    (α : N' ⟶ c.functor ⋙ N) (n : ℕ) (x : H N F n) :
    c.pull α n x = Functor.extComparison c.functor c.coeffHom α n x := by
  rw [Functor.extComparison_apply]
  rfl

/-- Pulling back the product `cup μ x y` along a comparison `c` and `η` gives the `μ'`-product of
the pull-backs of `x` and `y` along `c` and `η`. -/
lemma Comparison.pull_cup {N N' : AbFunctor A} {Θ : C ⥤ A} {Θ' : C' ⥤ A}
    {η : Θ' ⟶ c.functor ⋙ Θ} [HasFlatValues F] [HasFlatValues F'] [HasFlatValues N]
    {μ : (abTensor.obj F).obj F ⟶ F} {μ' : (abTensor.obj F').obj F' ⟶ F'} (hμ :
      (abTensor.map c.coeffHom).app (c.functor ⋙ F) ≫ (abTensor.obj F').map c.coeffHom ≫ μ' =
        c.functor.whiskerLeft μ ≫ c.coeffHom)
    (x : H (Θ ⋙ N) F a) (y : H (Θ ⋙ N') F b) (h : b + a = n) :
    c.pull (whiskerRight η ((abTensor.obj N).obj N')) n (cup μ x y h :) =
      cup μ' (c.pull (whiskerRight η N) a x) (c.pull (whiskerRight η N') b y) h := by
  have := HasFlatValues.toFunctor (F := F)
  have := HasFlatValues.toFunctor (F := F')
  have := HasFlatValues.toFunctor (F := N)
  have h_eta : (((objectwiseTensor C').map (whiskerRight η N)).app (Θ' ⋙ N') ≫
      ((objectwiseTensor C').obj (c.functor ⋙ Θ ⋙ N)).map (whiskerRight η N') :
        ((objectwiseTensor C').obj (Θ' ⋙ N)).obj (Θ' ⋙ N') ⟶
          c.functor ⋙ ((objectwiseTensor C).obj (Θ ⋙ N)).obj (Θ ⋙ N')) =
      whiskerRight η ((abTensor.obj N).obj N') :=
    abTensor_hom_ext fun _ _ _ ↦ rfl
  have h_tau := Functor.extComparison_externalProduct c.functor c.coeffHom c.coeffHom c.coeffHom
    hμ x y (whiskerRight η N) (whiskerRight η N') ((add_comm a b).trans h)
  rw [h_eta] at h_tau
  rw [pull_eq_extComparison, pull_eq_extComparison, cup_eq_externalProduct, cup_eq_externalProduct]
  exact (pull_eq_extComparison (c := c) (N := ((objectwiseTensor C).obj (Θ ⋙ N)).obj (Θ ⋙ N'))
    (whiskerRight η ((abTensor.obj N).obj N')) n _).trans h_tau

end New.Variety

end
