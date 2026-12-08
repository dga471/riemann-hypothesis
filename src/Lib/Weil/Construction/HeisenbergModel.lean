module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.PiTensorProduct
public import Lib.Speed
import TauCeti.Analysis.HeisenbergModel.Basic
import TauCeti.Analysis.HeisenbergModel.Model

/-!
# Heisenberg cocycles, vacua, the reproducing model and Schur's lemma

This file sets up an abstract setting for the Weil representation that covers the real places
and the adeles. The data are a topological abelian group `W` with a measure `μ`, a Heisenberg
cocycle `β` on `W`, and a vacuum `e` for it. It also defines multiplier actions of a group `G` on
`W`. The vacuum defines a space of integrable functions reproduced by a kernel, on which `W` acts
by a Heisenberg representation `ρ`. The file proves superposition and Schur's lemma for this model.

## Main definitions and results

* `New.Heisenberg W`: a continuous alternating bicharacter `β`, the cocycle of a Heisenberg group.
* `New.Heisenberg.IsVacuum`: a function `e` on `W` that plays the part of the matrix coefficient of
  a vacuum vector (a Gaussian, or a lattice indicator times a semicharacter).
* `New.Heisenberg.MultiplierAction`: a group `G` acting on `W` by symmetries, with a multiplier `Δ`
  that turns a double integral of `e` and `β` attached to the action into a given `c` (by default
  `1`).
* `New.Heisenberg.IsVacuum.Model`: integrable v with v x = ∫ v y β(y, x) e(x - y), a Banach space
  for the L¹ norm, with the representation `New.Heisenberg.IsVacuum.heisenbergRep`, the vector
  `New.Heisenberg.IsVacuum.vacElem` and the form `New.Heisenberg.IsVacuum.modelInner`.
* `New.Heisenberg.IsVacuum.eq_smul_one_of_commute`,
  `New.Heisenberg.IsVacuum.integral_form_eq_mul_modelInner`: Schur's lemma. A bounded operator that
  commutes with the representation is a scalar, and an invariant form given as an integral of
  bounded forms is a multiple of the inner product.

## Relation to the literature

Known; see `Lib.Weil.Construction.WeilOperators` for sources.
-/

@[expose] public section

noncomputable section

/-!
## Heisenberg cocycles, representations, vacua and multiplier actions

* `New.Heisenberg.Rep`: isometric operators `ρ x` with `ρ x ∘ ρ y = β x y • ρ (x + y)`.
-/

section Heisenberg

open MeasureTheory ComplexConjugate

variable (W : Type*) [AddCommGroup W] [TopologicalSpace W]

/-- A continuous function β on W × W, W an abelian group with a topology, with values of modulus
one, multiplicative in each variable, and β(x,x) = 1. -/
structure New.Heisenberg where
  /-- The bicharacter `β x y`, a complex-valued function on `W × W`. -/
  β : W → W → ℂ
  /-- `β` is multiplicative in its first variable. -/
  add_left (x x' y : W) : β (x + x') y = β x y * β x' y
  /-- `β` is multiplicative in its second variable. -/
  add_right (x y y' : W) : β x (y + y') = β x y * β x y'
  /-- `β` is alternating: it is `1` on the diagonal. -/
  self_eq_one (x : W) : β x x = 1
  /-- The values of `β` have modulus one. -/
  norm_eq_one (x y : W) : ‖β x y‖ = 1
  /-- `β` is jointly continuous on `W × W`. -/
  cont : Continuous fun p : W × W ↦ β p.1 p.2

namespace New.Heisenberg

variable {W} [MeasurableSpace W]
  (H : Heisenberg W) (μ : outParam (Measure W)) (e : outParam (W → ℂ))

/-- A representation of the Heisenberg datum `H`: linear isometries `ρ x`, `x : W`, of a complex
normed space `X`, with `ρ x ∘ ρ y = β x y • ρ (x + y)` and `(x, v) ↦ ρ x v` continuous. -/
structure Rep (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] where
  /-- The operator `ρ x` on `X` attached to the vector `x` of `W`. -/
  ρ : W → X →L[ℂ] X
  /-- The Heisenberg relation `ρ x ∘ ρ y = β x y • ρ (x + y)`. -/
  mul (x y : W) (v : X) : ρ x (ρ y v) = β H x y • ρ (x + y) v
  /-- Each `ρ x` is an isometry. -/
  norm_map (x : W) (v : X) : ‖ρ x v‖ = ‖v‖
  /-- The map `(x, v) ↦ ρ x v` is jointly continuous on `W × X`. -/
  cont : Continuous fun p : W × X ↦ ρ p.1 p.2

/-- The function e: W → ℂ is a vacuum for β and μ: continuous, integrable, even, real-valued,
e(0) = 1, and ∫ e(z)e(x−y−z)β(z,y)β(z+y,x) dμ(z) = e(y)e(x). -/
class IsVacuum where
  /-- `e` is continuous. -/
  cont : Continuous e
  /-- `e` is normalized to take the value `1` at the origin. -/
  apply_zero : e 0 = 1
  /-- `e` is even. -/
  apply_neg (x : W) : e (-x) = e x
  /-- `e` is real-valued. -/
  conj_apply (x : W) : conj (e x) = e x
  /-- The key identity: the convolution of `e` with itself at `x - y`, twisted by
  `β z y * β (z + y) x`, is `e y * e x`. -/
  twisted_conv (y x : W) :
      ∫ z : W, e z * (β H z y * (β H (z + y) x * e (x - (z + y)))) ∂μ = e y * e x
  /-- `e` is integrable for `μ`. -/
  integrable : Integrable e μ

/-- The action of G on W preserves β and μ, and a continuous multiplier Δ: G → ℂ has Δ(1) = 1,
Δ(g⁻¹) = conj Δ(g), Δ(g)Δ(h)Δ((gh)⁻¹) ∬ e(hx)e(ghy)β(x,y)e(x+y) = c(g,h). -/
structure MultiplierAction (G : Type*) [Group G] [TopologicalSpace G] [DistribMulAction G W]
    (c : G → G → ℂ := 1) where
  /-- The action of `G` on `W` preserves `β`. -/
  beta_smul (g : G) (x y : W) : β H (g • x) (g • y) = β H x y
  /-- The action of `G` on `W` preserves the measure `μ`. -/
  measurePreserving (g : G) : MeasurePreserving (g • ·) μ μ
  /-- The multiplier `Δ`, a complex-valued function on `G`. -/
  Δ : G → ℂ
  /-- The multiplier is continuous. -/
  continuous_delta : Continuous Δ
  /-- The multiplier is `1` at the identity. -/
  Δ_one : Δ 1 = 1
  /-- The multiplier takes inverses to complex conjugates. -/
  Δ_inv (g : G) : Δ g⁻¹ = conj (Δ g)
  /-- The double integral of `e (h • x) * e ((g * h) • y) * β x y * e (x + y)` times
  `Δ g * Δ h * Δ (g * h)⁻¹` is the prescribed value `c g h` (by default `1`). -/
  cocycle (g h : G) :
      Δ g * Δ h * Δ (g * h)⁻¹ *
        ∫ x : W, ∫ y : W, e (h • x) * e ((g * h) • y) * β H x y * e (x + y) ∂μ ∂μ = c g h

end New.Heisenberg

end Heisenberg

/-!
## First properties of cocycles, representations and vacua

* `New.Heisenberg.IsVacuum.integral_norm_sq_eq_one`, `New.Heisenberg.IsVacuum.norm_le_one`: a vacuum
  has `L²` norm one and is bounded by one.
-/

section HeisenbergBasic

open MeasureTheory Complex

namespace New.Heisenberg

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W] {H : Heisenberg W}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  (R : H.Rep X) (x y : W) (w : X) {mW : MeasurableSpace W} {μ : Measure W} {e : W → ℂ}

attribute [fun_prop] cont Rep.cont

private def toTauCeti (H : Heisenberg W) : TauCeti.HeisenbergDatum W where
  toFun := H.β
  map_add_left' := H.add_left
  map_add_right' := H.add_right
  apply_self' := H.self_eq_one
  norm_apply' := H.norm_eq_one
  continuous_uncurry' := H.cont

private lemma toTauCeti_apply (H : Heisenberg W) (x y : W) : H.toTauCeti x y = H.β x y := rfl

private def Rep.toTauCeti (R : H.Rep X) : H.toTauCeti.Representation X where
  toFun := R.ρ
  apply_apply' := R.mul
  norm_apply' := R.norm_map
  continuous_uncurry' := R.cont

private lemma Rep.toTauCeti_apply (R : H.Rep X) (x : W) (v : X) : R.toTauCeti x v = R.ρ x v := rfl

private lemma IsVacuum.toTauCeti (he : H.IsVacuum μ e) : H.toTauCeti.IsVacuum μ e where
  continuous := he.cont
  integrable := he.integrable
  apply_zero := he.apply_zero
  apply_neg := he.apply_neg
  conj_apply := he.conj_apply
  integral_mul_apply := he.twisted_conv

/-- The cocycle coefficient `H.β x y` is nonzero for all elements `x, y`. -/
@[simp]
lemma beta_ne_zero : H.β x y ≠ 0 := H.toTauCeti.apply_ne_zero x y

/-- The cocycle `H.β 0 y` evaluated at zero on the left equals 1. -/
@[simp]
lemma beta_zero_left : H.β 0 y = 1 := H.toTauCeti.zero_apply y

/-- The product relation `H.β x y * H.β y x = 1` for the Heisenberg cocycle. -/
@[simp]
lemma beta_mul_beta : H.β x y * H.β y x = 1 := H.toTauCeti.apply_mul_apply_swap x y

/-- The cocycle `H.β y 0` evaluated at zero on the right equals 1. -/
@[simp]
lemma beta_zero_right : H.β y 0 = 1 := H.toTauCeti.apply_zero y

/-- Negating the first argument flips the multiplier: `H.β (-x) y = H.β y x`. -/
@[simp]
lemma beta_neg_left : H.β (-x) y = H.β y x := H.toTauCeti.neg_apply x y

@[simp]
lemma beta_neg_right : H.β x (-y) = H.β y x := H.toTauCeti.apply_neg x y

/-- Complex conjugation of `H.β x y` yields the transposed multiplier `H.β y x`. -/
@[simp]
lemma conj_beta : starRingEnd ℂ (H.β x y) = H.β y x := H.toTauCeti.conj_apply x y

/-- In a Heisenberg representation, `ρ 0` is the identity. -/
@[simp]
lemma Rep.rho_zero_apply : R.ρ 0 w = w := R.toTauCeti.zero_apply w

/-- A vacuum has `L²` norm one. -/
lemma IsVacuum.integral_norm_sq_eq_one (he : H.IsVacuum μ e) : ∫ x : W, ‖e x‖ ^ 2 ∂μ = 1 :=
  he.toTauCeti.integral_norm_sq_eq_one

/-- A vacuum is bounded by one in absolute value. -/
lemma IsVacuum.norm_le_one (he : H.IsVacuum μ e) : ‖e x‖ ≤ 1 :=
  he.toTauCeti.norm_le_one x

end New.Heisenberg

end HeisenbergBasic

/-!
## A Heisenberg representation twisted by a group element

A group `G` acting on `W` and preserving the bicharacter `β` (a part of
`New.Heisenberg.MultiplierAction`) twists any Heisenberg representation: `New.Heisenberg.Rep.moveBy`
is `x ↦ ρ (g • x)`.
-/

namespace New.Heisenberg.Rep

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W]
  {H : Heisenberg W} [MeasurableSpace W]
  {μ : MeasureTheory.Measure W} {e : W → ℂ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (R : H.Rep X)
  {G : Type*} [Group G] [TopologicalSpace G] [DistribMulAction G W] [ContinuousSMul G W]
  {c : G → G → ℂ} (A : H.MultiplierAction μ e G c) (g : G)

/-- The representation `x ↦ R.ρ (g • x)`; it is again a representation of `H` because `g` preserves
`β`. -/
@[simps]
def moveBy : H.Rep X where
  ρ := (R.ρ <| g • ·)
  mul := by simp [A.beta_smul, mul]
  norm_map := by simp [norm_map]
  cont := by fun_prop

@[simp]
lemma moveBy_one : R.moveBy A 1 = R := by simp [moveBy]

end New.Heisenberg.Rep

/-!
## The L¹ reproducing model of a vacuum and Schur's lemma

* `New.Heisenberg.Rep.integrated`: the integrated action ∫ v y • R.ρ y f on any representation R.
* `New.Heisenberg.IsVacuum.map_eq_integral`, `New.Heisenberg.IsVacuum.hom_ext` (superposition):
  every v is the integral of the translates of the vacuum against v, so these translates determine
  bounded maps.
* `New.Heisenberg.IsVacuum.integrated_eq_smul`: in the model itself, the integrated action of v on
  w is w(0) • v.
-/

section Model

open MeasureTheory ComplexConjugate Subtype LinearMap DFunLike

namespace New.Heisenberg

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W]
  (H : Heisenberg W) [MeasurableSpace W] {μ : Measure W}
  {e : W → ℂ} [he : IsVacuum H μ e]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-! ### The space and its norm -/

variable [IsTopologicalAddGroup W] [BorelSpace W] [SecondCountableTopology W]
variable [μ.IsAddHaarMeasure]

/-- The complex subspace of integrable functions v on W satisfying the reproducing identity v(x) = ∫
v(y) β(y,x) e(x−y) dμ(y) for every x. -/
def IsVacuum.modelSubmodule : Submodule ℂ (W → ℂ) where
  carrier := {v : W → ℂ | Integrable v μ ∧ ∀ x : W, ∫ y : W, v y * (H.β y x * e (x - y)) ∂μ = v x}
  add_mem' := by
    let _ := ‹SecondCountableTopology W›
    intro u v hu hv
    refine ⟨hu.1.add hv.1, fun x ↦ ?_⟩
    simp only [Pi.add_apply, add_mul]
    have h1 : Integrable (fun y : W ↦ u y * (H.β y x * e (x - y))) μ :=
      he.toTauCeti.integrable_mul_kernel x hu.1
    have h2 : Integrable (fun y : W ↦ v y * (H.β y x * e (x - y))) μ :=
      he.toTauCeti.integrable_mul_kernel x hv.1
    rw [integral_add h1 h2, hu.2, hv.2]
  zero_mem' := by simp
  smul_mem' := by simp_all [mul_assoc, Integrable.smul, integral_const_mul]

/-- The space of integrable v with v(x) = ∫ v(y) β(y,x) e(x−y) dμ(y), as a type; it carries the
L¹ norm. -/
def IsVacuum.Model : Type _ := ↥he.modelSubmodule

deriving instance AddCommGroup, Module ℂ for (he.Model)

-- An element of the model is read as a function on `W`.
instance : CoeFun he.Model fun _ ↦ W → ℂ := ⟨val⟩

/-- The complex-linear map sending a function in the reproducing space to its class in L¹(W, μ). -/
def IsVacuum.toL1 : he.Model →ₗ[ℂ] W →₁[μ] ℂ where
  toFun v := v.property.1.toL1
  map_add' := by tauto
  map_smul' := by tauto

instance : NormedAddCommGroup he.Model :=
  .induced _ _ he.toL1 fun v w h ↦ Subtype.ext <| funext fun x ↦ by
    -- functions that agree almost everywhere have the same reproducing integrals
    rw [← v.prop.2 x, ← w.prop.2 x]
    exact integral_congr_ae (.mul_right (by simp_all [IsVacuum.toL1, coe]))

instance : NormedSpace ℂ he.Model := .induced ..

namespace IsVacuum

variable {H} (x : W) (v w : Model H)

section

omit [μ.IsAddHaarMeasure]

@[simp]
lemma add_apply : (v + w) x = v x + w x := rfl

@[simp]
lemma smul_apply (c : ℂ) : (c • v) x = c * v x := rfl

@[simp]
lemma zero_apply : (0 : Model H) x = 0 := rfl

@[ext]
lemma ext {v w : Model H} : (∀ x : W, v x = w x) → v = w := Subtype.ext ∘ funext

/-- For a vacuum `e` of `H` and `μ`, the model `Model H` is the space of integrable `v` with
v(x) = ∫ v(y) β(y,x) e(x−y) dμ(y). The norm of the model is the L¹ norm ∫ ‖v x‖ dμ. -/
lemma norm_eq_integral_norm : ‖v‖ = ∫ x : W, ‖v x‖ ∂μ :=
  L1.norm_of_fun_eq_integral_norm (And.left v.prop)

/-- Every element of `Model H` is integrable with respect to `μ`. -/
lemma Model.integrable : Integrable (⇑v) μ := And.left v.prop

/-- The reproducing identity of an element v of the model: ∫ v(y) β(y, x) e(x - y) dμ(y) = v(x). -/
lemma Model.integral_mul_beta_mul_eq : ∫ y : W, v y * (H.β y x * e (x - y)) ∂μ = v x :=
  And.right v.prop x

private local instance : H.toTauCeti.IsVacuum μ e := he.toTauCeti

private def toTauCetiEquiv :
    he.Model ≃ₗᵢ[ℂ] TauCeti.ReproducingModel H.toTauCeti μ e where
  toFun v := TauCeti.ReproducingModel.mk (⇑v) v.integrable v.integral_mul_beta_mul_eq
  invFun v := ⟨v, v.integrable, v.integral_mul_kernel⟩
  left_inv v := ext fun x ↦ TauCeti.ReproducingModel.mk_apply ..
  right_inv v := TauCeti.ReproducingModel.ext fun x ↦ TauCeti.ReproducingModel.mk_apply ..
  map_add' u v := TauCeti.ReproducingModel.ext fun x ↦ by
    rw [TauCeti.ReproducingModel.add_apply]
    exact (TauCeti.ReproducingModel.mk_apply ..).trans <|
      (add_apply x u v).trans <|
        congrArg₂ (· + ·) (TauCeti.ReproducingModel.mk_apply ..).symm
          (TauCeti.ReproducingModel.mk_apply ..).symm
  map_smul' c v := TauCeti.ReproducingModel.ext fun x ↦ by
    rw [RingHom.id_apply, TauCeti.ReproducingModel.smul_apply]
    exact (TauCeti.ReproducingModel.mk_apply ..).trans <|
      (smul_apply x v c).trans <|
        congrArg (c * ·) (TauCeti.ReproducingModel.mk_apply ..).symm
  norm_map' v := by
    change ‖TauCeti.ReproducingModel.mk (⇑v) v.integrable v.integral_mul_beta_mul_eq‖ = ‖v‖
    rw [TauCeti.ReproducingModel.norm_eq_integral_norm, norm_eq_integral_norm]
    exact integral_congr_ae (.of_forall fun x ↦ congrArg (‖·‖)
      (TauCeti.ReproducingModel.mk_apply x (⇑v) v.integrable v.integral_mul_beta_mul_eq))

private lemma toTauCetiEquiv_apply : he.toTauCetiEquiv v x = v x :=
  TauCeti.ReproducingModel.mk_apply ..

private lemma toTauCetiEquiv_symm_apply (u : TauCeti.ReproducingModel H.toTauCeti μ e) :
    he.toTauCetiEquiv.symm u x = u x := rfl

private abbrev toTauCetiCLM :
    he.Model →L[ℂ] TauCeti.ReproducingModel H.toTauCeti μ e :=
  he.toTauCetiEquiv.toLinearIsometry.toContinuousLinearMap

private abbrev symmTauCetiCLM :
    TauCeti.ReproducingModel H.toTauCeti μ e →L[ℂ] he.Model :=
  he.toTauCetiEquiv.symm.toLinearIsometry.toContinuousLinearMap

private lemma toTauCetiCLM_apply : he.toTauCetiCLM v = he.toTauCetiEquiv v := rfl

private lemma symmTauCetiCLM_apply (u : TauCeti.ReproducingModel H.toTauCeti μ e) :
    he.symmTauCetiCLM u = he.toTauCetiEquiv.symm u := rfl

end

private local instance : H.toTauCeti.IsVacuum μ e := he.toTauCeti

omit [μ.IsAddHaarMeasure] in
/-- An element of the model is bounded by its L¹ norm. -/
@[local simp]
lemma norm_apply_le : ‖v x‖ ≤ ‖v‖ := by
  simpa only [toTauCetiEquiv_apply, he.toTauCetiEquiv.norm_map] using
    (he.toTauCetiEquiv v).norm_apply_le x

section

omit [μ.IsAddHaarMeasure]

/-- Let e be a vacuum for β and the measure μ. Every element of `Model H`, the space of
integrable v with v(x) = ∫ v(y) β(y,x) e(x−y) dμ(y), is a continuous function on `W`. -/
@[fun_prop]
lemma continuous : Continuous v := by
  have h : (⇑(he.toTauCetiEquiv v) : W → ℂ) = ⇑v := funext fun x ↦ toTauCetiEquiv_apply x v
  simpa only [h] using (he.toTauCetiEquiv v).continuous

/-! ### The representation, the vacuum vector and the inner product -/

/-- The Heisenberg representation on the model: y acts by the L¹ isometry that sends v to
x ↦ β(y, x) v(x - y), see `New.Heisenberg.IsVacuum.heisenbergOp_apply`. -/
def heisenbergRep : H.Rep he.Model :=
  -- the twisted translation `x ↦ H.β y x * v (x - y)`, an isometry for the `L¹` norm
  let ρ (y : W) : he.Model →ₗᵢ[ℂ] he.Model :=
    { toFun v :=
        ⟨fun x ↦ H.β y x * v.val (x - y),
          by
            have h := (TauCeti.ReproducingModel.heisenbergRep (β := H.toTauCeti) (μ := μ)
              (e := e) y (he.toTauCetiEquiv v)).integrable
            refine h.congr (.of_forall fun x ↦ ?_)
            rw [TauCeti.ReproducingModel.heisenbergRep_apply, toTauCeti_apply,
              toTauCetiEquiv_apply],
          fun x ↦ by
            have h := (TauCeti.ReproducingModel.heisenbergRep (β := H.toTauCeti) (μ := μ)
              (e := e) y (he.toTauCetiEquiv v)).integral_mul_kernel x
            simpa only [TauCeti.ReproducingModel.heisenbergRep_apply, toTauCeti_apply,
              toTauCetiEquiv_apply] using h⟩
      map_add' v w := ext fun x ↦ mul_add (H.β y x) (v (x - y)) (w (x - y))
      map_smul' c v := ext fun x ↦ mul_left_comm (H.β y x) c (v (x - y))
      norm_map' v := by
        have h := (TauCeti.ReproducingModel.heisenbergRep (β := H.toTauCeti) (μ := μ)
          (e := e)).norm_apply y (he.toTauCetiEquiv v)
        rw [TauCeti.ReproducingModel.norm_eq_integral_norm, he.toTauCetiEquiv.norm_map] at h
        rw [norm_eq_integral_norm]
        change ∫ x : W, ‖H.β y x * v (x - y)‖ ∂μ = ‖v‖
        simpa only [TauCeti.ReproducingModel.heisenbergRep_apply, toTauCeti_apply,
          toTauCetiEquiv_apply] using h }
  { ρ y := (ρ y).toContinuousLinearMap
    mul x y v := ext fun z ↦ by
      have h := DFunLike.congr_fun
        ((TauCeti.ReproducingModel.heisenbergRep (β := H.toTauCeti) (μ := μ) (e := e)).apply_apply
          x y (he.toTauCetiEquiv v)) z
      change H.β x z * (H.β y (z - x) * v (z - x - y)) =
        H.β x y * (H.β (x + y) z * v (z - (x + y)))
      simpa only [TauCeti.ReproducingModel.heisenbergRep_apply, TauCeti.ReproducingModel.smul_apply,
        toTauCeti_apply, toTauCetiEquiv_apply] using h
    norm_map y := (ρ y).norm_map
    cont := by
      have hcont := (TauCeti.ReproducingModel.heisenbergRep (β := H.toTauCeti) (μ := μ)
        (e := e)).continuous_uncurry
      have h_eq : (fun p : W × he.Model ↦ (ρ p.1).toContinuousLinearMap p.2) =
          fun p ↦ he.toTauCetiEquiv.symm
            (TauCeti.ReproducingModel.heisenbergRep p.1 (he.toTauCetiEquiv p.2)) := by
        ext ⟨y, v⟩ x
        rw [toTauCetiEquiv_symm_apply, TauCeti.ReproducingModel.heisenbergRep_apply,
          toTauCeti_apply, toTauCetiEquiv_apply]
        rfl
      rw [h_eq]
      exact he.toTauCetiEquiv.symm.continuous.comp
        (hcont.comp (continuous_fst.prodMk (he.toTauCetiEquiv.continuous.comp continuous_snd))) }

/-- For `x` in `W`, the bounded operator on the reproducing space sending `v` to the function
`z ↦ β x z * v (z - x)`. -/
abbrev heisenbergOp : Model H →L[ℂ] Model H := heisenbergRep.ρ x

/-- The function e itself, viewed as an element of the reproducing space it defines. -/
def vacElem : Model H := ⟨e, he.integrable, by simpa [he.apply_zero] using he.twisted_conv 0⟩

/-- The continuous linear functional on `Model H` that evaluates an element at the point `x`. -/
def valueAt : Model H →L[ℂ] ℂ := mkContinuous (by use! (· x) <;> simp) 1 (by simp [coe])

/-- For σ an isometric ring endomorphism of ℂ and strongly continuous linear contractions K(y):
X → Y, the bounded σ-semilinear map v ↦ (x ↦ ∫ σ(v(y)) K(y)x dμ(y)) on the reproducing
space. -/
def kernelIntegral (σ : ℂ →+* ℂ) [RingHomIsometric σ] (K : W → X →L[ℂ] Y)
    (hK : ∀ x : X, Continuous (K · x)) (hC : ∀ (y : W) (x : X), ‖K y x‖ ≤ ‖x‖) :
    he.Model →SL[σ] X →L[ℂ] Y :=
  -- the integrand `σ (v y) • K y x` is dominated by `‖v y‖ * ‖x‖`
  have h_dom (v : he.Model) (x : X) : Integrable (fun y : W ↦ ‖v y‖ * ‖x‖) μ :=
    v.property.1.norm.mul_const ‖x‖
  have h_int (v : he.Model) (x : X) : Integrable (fun y : W ↦ σ (v y) • K y x) μ :=
    (h_dom v x).mono'
      ((σ.isometry.continuous.comp' (continuous v)).fun_smul (hK x)).aestronglyMeasurable
      (by simp [hC, norm_smul, mul_le_mul])
  mkContinuous₂
    (mk₂'ₛₗ σ (RingHom.id ℂ) (fun v x ↦ ∫ y : W, σ (v y) • K y x ∂μ)
      (by simp [add_smul, h_int, integral_add]) (by simp [← integral_smul, smul_smul])
      (by simp [h_int, integral_add]) (by simp [← integral_smul, mul_comm, smul_smul]))
    1 fun v x ↦ by
      simpa [norm_eq_integral_norm, integral_mul_const] using
        norm_integral_le_of_norm_le (h_dom v x) (by simp [hC, norm_smul, mul_le_mul])

/-- The bounded sesquilinear form on the reproducing space sending (v, w) to ∫ conj(v) w dμ,
conjugate-linear in the first argument. -/
def modelInner : Model H →L⋆[ℂ] Model H →L[ℂ] ℂ :=
  kernelIntegral (starRingEnd ℂ) valueAt continuous norm_apply_le

@[simp]
lemma valueAt_apply : valueAt x v = v x := rfl

@[simp]
lemma vacElem_apply : he.vacElem x = e x := rfl

end

@[simp]
lemma heisenbergOp_apply (y : W) : heisenbergOp y v x = H.β y x * v (x - y) := rfl

attribute [irreducible] heisenbergRep

private lemma toTauCetiEquiv_heisenbergOp (y : W) (v : Model H) :
    he.toTauCetiEquiv (heisenbergOp y v) =
      TauCeti.ReproducingModel.heisenbergRep y (he.toTauCetiEquiv v) :=
  TauCeti.ReproducingModel.ext fun x ↦ by
    rw [toTauCetiEquiv_apply, heisenbergOp_apply, TauCeti.ReproducingModel.heisenbergRep_apply,
      toTauCeti_apply, toTauCetiEquiv_apply]

omit [μ.IsAddHaarMeasure] in
private lemma toTauCetiEquiv_vacElem :
    he.toTauCetiEquiv vacElem = TauCeti.ReproducingModel.vacuum :=
  TauCeti.ReproducingModel.ext fun x ↦ by
    rw [toTauCetiEquiv_apply, vacElem_apply, TauCeti.ReproducingModel.vacuum_apply]

omit [μ.IsAddHaarMeasure] in
/-- The function ‖v(·)‖² is integrable for v in the model: v is integrable and bounded by its
norm. -/
lemma integrable_norm_sq : Integrable (‖v ·‖ ^ 2) μ := by
  simpa only [toTauCetiEquiv_apply] using (he.toTauCetiEquiv v).integrable_norm_sq

omit [μ.IsAddHaarMeasure] in
/-- The inner product of two elements `v`, `w` of the model is `∫ conj (v x) * w x ∂μ`. -/
@[local simp]
lemma modelInner_apply : modelInner v w = ∫ x : W, conj (v x) * w x ∂μ := rfl

omit [μ.IsAddHaarMeasure] in
private lemma modelInner_eq_innerSL :
    modelInner v w =
      TauCeti.ReproducingModel.innerSL (he.toTauCetiEquiv v) (he.toTauCetiEquiv w) := by
  simpa only [modelInner_apply, toTauCetiEquiv_apply] using
    (TauCeti.ReproducingModel.innerSL_apply (he.toTauCetiEquiv v) (he.toTauCetiEquiv w)).symm

omit [μ.IsAddHaarMeasure] in
/-- The inner product is Hermitian: conj ⟨v, w⟩ = ⟨w, v⟩. -/
lemma conj_modelInner : conj (modelInner v w) = modelInner w v := by
  simpa only [modelInner_eq_innerSL] using
    TauCeti.ReproducingModel.conj_innerSL (he.toTauCetiEquiv v) (he.toTauCetiEquiv w)

/-- The Heisenberg operators preserve the inner product of the model. -/
lemma modelInner_heisenbergOp :
    modelInner (heisenbergOp x v) (heisenbergOp x w) = modelInner v w := by
  simpa only [modelInner_eq_innerSL, toTauCetiEquiv_heisenbergOp] using
    TauCeti.ReproducingModel.innerSL_heisenbergRep (he.toTauCetiEquiv v) (he.toTauCetiEquiv w) x

/-- Reproducing property: for v in the reproducing space of a vacuum e and x in W, the inner
product ⟨ρ(x)vac, v⟩ equals v(x). -/
@[simp]
lemma modelInner_heisenbergOp_vacElem : modelInner (heisenbergOp x vacElem) v = v x := by
  simpa only [modelInner_eq_innerSL, toTauCetiEquiv_heisenbergOp, toTauCetiEquiv_vacElem,
    toTauCetiEquiv_apply] using
    TauCeti.ReproducingModel.innerSL_heisenbergRep_vacuum (he.toTauCetiEquiv v) x

omit [μ.IsAddHaarMeasure] in
/-- Expresses `modelInner v v` as the real `L²` integral `∫ x, ‖v x‖ ^ 2 ∂μ`, used in
`eq_zero_of_modelInner_self` to prove definiteness. -/
lemma modelInner_self : modelInner v v = ∫ x : W, ‖v x‖ ^ 2 ∂μ := by
  simpa only [modelInner_eq_innerSL, toTauCetiEquiv_apply] using
    TauCeti.ReproducingModel.innerSL_self (he.toTauCetiEquiv v)

/-- The inner product of the model is definite: if ⟨v, v⟩ = 0, then v = 0. -/
lemma eq_zero_of_modelInner_self {v : he.Model} (h : he.modelInner v v = 0) : v = 0 := by
  let _ := ‹μ.IsAddHaarMeasure›
  rw [modelInner_eq_innerSL] at h
  exact he.toTauCetiEquiv.injective
    ((TauCeti.ReproducingModel.eq_zero_of_innerSL_self h).trans (map_zero _).symm)

end IsVacuum

private local instance : H.toTauCeti.IsVacuum μ e := he.toTauCeti

/-- The model is complete, hence a Banach space. -/
instance : CompleteSpace he.Model :=
  he.toTauCetiEquiv.toIsometryEquiv.completeSpace_iff.mpr inferInstance

variable {H} [CompleteSpace X]
  (R : H.Rep X) (T : X →L[ℂ] Y) (x : W) (v w : IsVacuum.Model H) (f : X) [CompleteSpace Y]

/-! ### The integrated action -/

/-- The integrated action of the model on a representation R in a complex Banach space X: the
bounded bilinear map (v, f) ↦ ∫ v(y) • R.ρ y f dμ(y), see `New.Heisenberg.Rep.integrated_apply`. -/
def Rep.integrated : he.Model →L[ℂ] X →L[ℂ] X :=
  he.kernelIntegral (RingHom.id ℂ) R.ρ (by fun_prop) (by simp [norm_map])

omit [μ.IsAddHaarMeasure] [CompleteSpace X] in
/-- The integrated action of `v : Model H` on `f : X` is the Bochner integral
`∫ y, v y • R.ρ y f ∂μ`. -/
lemma Rep.integrated_apply : R.integrated v f = ∫ y : W, v y • R.ρ y f ∂μ := rfl

omit [μ.IsAddHaarMeasure] [CompleteSpace X] in
private lemma Rep.integrated_eq_tauCeti :
    R.integrated v f = R.toTauCeti.integrated μ e (he.toTauCetiEquiv v) f := by
  simpa only [Rep.integrated_apply, IsVacuum.toTauCetiEquiv_apply, Rep.toTauCeti_apply] using
    (R.toTauCeti.integrated_apply (μ := μ) (e := e) (he.toTauCetiEquiv v) f).symm

omit [μ.IsAddHaarMeasure] in
/-- A bounded operator T passes under the integral that defines the integrated action. -/
lemma Rep.map_integrated_eq_integral : T (R.integrated v f) = ∫ y : W, v y • T (R.ρ y f) ∂μ := by
  simpa only [Rep.integrated_eq_tauCeti, IsVacuum.toTauCetiEquiv_apply, Rep.toTauCeti_apply] using
    R.toTauCeti.map_integrated T (he.toTauCetiEquiv v) f

/-- The integrated action turns the operator ρ(x) of the model into the operator R.ρ x. -/
@[simp]
lemma Rep.integrated_heisenbergOp :
    R.integrated (he.heisenbergOp x v) f = R.ρ x (R.integrated v f) := by
  simpa only [Rep.integrated_eq_tauCeti, IsVacuum.toTauCetiEquiv_heisenbergOp,
    Rep.toTauCeti_apply] using
    R.toTauCeti.integrated_heisenbergRep (he.toTauCetiEquiv v) f x

omit [μ.IsAddHaarMeasure] in
/-- A bounded operator T from X to Y that intertwines the representations R and R' commutes with
their integrated actions. -/
lemma Rep.map_integrated {R' : H.Rep Y} (hT : ∀ (y : W) (f : X), T (R.ρ y f) = R'.ρ y (T f)) :
    T (R.integrated v f) = R'.integrated v (T f) := by
  simpa only [Rep.integrated_eq_tauCeti] using
    R.toTauCeti.map_integrated_of_intertwines T (he.toTauCetiEquiv v) f (ϱ' := R'.toTauCeti) hT

namespace IsVacuum

/-! ### Bounded maps and invariant forms on the model -/

omit [μ.IsAddHaarMeasure] in
/-- For a representation R on the model itself, the value at x of the integrated action of v on w
is ∫ v(y) (R.ρ y w)(x) dμ(y). -/
lemma integrated_apply_eq_integral (R : H.Rep (Model H)) :
    R.integrated v w x = ∫ y : W, v y * R.ρ y w x ∂μ :=
  R.map_integrated_eq_integral (valueAt x) v w

/-- Integrating the translates ρ(y) vac of the vacuum against v gives back v: the reproducing
identity in operator form. -/
lemma integrated_vacElem : he.heisenbergRep.integrated v vacElem = v := by
  apply he.toTauCetiEquiv.injective
  have h := he.heisenbergRep.map_integrated_eq_integral he.toTauCetiCLM v vacElem
  rw [toTauCetiCLM_apply] at h
  rw [h]
  simpa only [toTauCetiCLM_apply, toTauCetiEquiv_heisenbergOp, toTauCetiEquiv_vacElem,
    ← toTauCetiEquiv_apply, ← TauCeti.HeisenbergDatum.Representation.integrated_apply] using
    TauCeti.ReproducingModel.integrated_vacuum (he.toTauCetiEquiv v)

/-- Superposition: for a bounded linear map T from the reproducing space to a complex Banach space
and any v in the reproducing space, Tv = ∫ v(y) T(ρ(y)vac) dμ(y). -/
lemma map_eq_integral (T : Model H →L[ℂ] Y) :
    T v = ∫ y : W, v y • T (heisenbergOp y vacElem) ∂μ := by
  simpa only [ContinuousLinearMap.comp_apply, symmTauCetiCLM_apply, toTauCetiEquiv_apply,
    ← toTauCetiEquiv_vacElem, ← toTauCetiEquiv_heisenbergOp,
    LinearIsometryEquiv.symm_apply_apply] using
    TauCeti.ReproducingModel.map_eq_integral (he.toTauCetiEquiv v) (T.comp he.symmTauCetiCLM)

/-- Two bounded operators from the model to a Banach space that agree on the translates ρ(y) vac
of the vacuum are equal. -/
lemma hom_ext {L L' : Model H →L[ℂ] Y}
    (h : ∀ y : W, L (heisenbergOp y vacElem) = L' (heisenbergOp y vacElem)) : L = L' := by
  have h' : L.comp he.symmTauCetiCLM = L'.comp he.symmTauCetiCLM :=
    TauCeti.ReproducingModel.hom_ext fun y ↦ by
      simpa only [ContinuousLinearMap.comp_apply, symmTauCetiCLM_apply, ← toTauCetiEquiv_vacElem,
        ← toTauCetiEquiv_heisenbergOp, LinearIsometryEquiv.symm_apply_apply] using h y
  ext v
  simpa only [ContinuousLinearMap.comp_apply, symmTauCetiCLM_apply,
    LinearIsometryEquiv.symm_apply_apply] using DFunLike.congr_fun h' (he.toTauCetiEquiv v)

/-- For v, w in the reproducing space of a vacuum e, with its Heisenberg representation ρ, one
has ∫ v(y) ρ(y)w dμ(y) = w(0)·v.

A special case of the Moyal identity (orthogonality relations for the Heisenberg representation), in
operator form with one vector the vacuum. -/
@[simp]
lemma integrated_eq_smul : he.heisenbergRep.integrated v w = w 0 • v := by
  apply he.toTauCetiEquiv.injective
  have h := he.heisenbergRep.map_integrated_eq_integral he.toTauCetiCLM v w
  rw [toTauCetiCLM_apply] at h
  rw [h, map_smul]
  simpa only [toTauCetiCLM_apply, toTauCetiEquiv_heisenbergOp, ← toTauCetiEquiv_apply,
    ← TauCeti.HeisenbergDatum.Representation.integrated_apply] using
    TauCeti.ReproducingModel.integrated_eq_smul (he.toTauCetiEquiv v) (he.toTauCetiEquiv w)

private lemma symm_heisenbergRep (y : W) (u : TauCeti.ReproducingModel H.toTauCeti μ e) :
    he.toTauCetiEquiv.symm (TauCeti.ReproducingModel.heisenbergRep y u) =
      heisenbergOp y (he.toTauCetiEquiv.symm u) :=
  he.toTauCetiEquiv.injective (by simp [toTauCetiEquiv_heisenbergOp])

/-- Schur's lemma for the model: a bounded operator that commutes with the Heisenberg operators is a
scalar, namely the value at `0` of the image of the vacuum. -/
lemma eq_smul_one_of_commute (T : Model H →L[ℂ] Model H)
    (hT : ∀ y : W, Commute T (heisenbergOp y)) :
    T = T vacElem 0 • 1 := by
  let T' := he.toTauCetiCLM.comp (T.comp he.symmTauCetiCLM)
  have hT' : ∀ y : W, Commute T' (TauCeti.ReproducingModel.heisenbergRep y) := fun y ↦ by
    ext1 u
    have hc := DFunLike.congr_fun (hT y).eq (he.toTauCetiEquiv.symm u)
    simpa only [mul_apply_eq_comp, T', ContinuousLinearMap.comp_apply, toTauCetiCLM_apply,
      symmTauCetiCLM_apply, symm_heisenbergRep, ← toTauCetiEquiv_heisenbergOp,
      LinearIsometryEquiv.symm_apply_apply] using congrArg he.toTauCetiEquiv hc
  have h := TauCeti.ReproducingModel.eq_smul_one_of_commute T' hT'
  ext1 v
  apply he.toTauCetiEquiv.injective
  simpa only [T', ContinuousLinearMap.comp_apply, toTauCetiCLM_apply, symmTauCetiCLM_apply,
    ← toTauCetiEquiv_vacElem, LinearIsometryEquiv.symm_apply_apply, toTauCetiEquiv_apply,
    _root_.smul_apply, one_apply_eq_self, map_smul] using DFunLike.congr_fun h (he.toTauCetiEquiv v)

/-- A bounded continuous K from W to a Banach space X yields a bounded linear map L from the model
to X (in the proof, L v = ∫ v y • K y) that behaves as if it sent the translate
`heisenbergOp y vacElem` of the vacuum to K y: if bounded maps M, N into the Banach space Y satisfy
M (K y) = N (heisenbergOp y vacElem) for all y, then M ∘ L = N. -/
lemma exists_lift {K : W → X} (hK : Continuous K) {C : ℝ} (hC : ∀ y : W, ‖K y‖ ≤ C) :
    ∃ L : Model H →L[ℂ] X, ∀ (M : X →L[ℂ] Y) (N : Model H →L[ℂ] Y),
      (∀ y : W, M (K y) = N (heisenbergOp y vacElem)) → ∀ v : Model H, M (L v) = N v := by
  obtain ⟨L', hL'⟩ := TauCeti.ReproducingModel.exists_lift (β := H.toTauCeti) (μ := μ) (e := e)
    (Y := Y) hK hC
  refine ⟨L'.comp he.toTauCetiCLM, fun M N hMN v ↦ ?_⟩
  simpa only [ContinuousLinearMap.comp_apply, toTauCetiCLM_apply, symmTauCetiCLM_apply,
    LinearIsometryEquiv.symm_apply_apply] using
    hL' M (N.comp he.symmTauCetiCLM) (fun y ↦ by
      simpa only [ContinuousLinearMap.comp_apply, symmTauCetiCLM_apply, ← toTauCetiEquiv_vacElem,
        ← toTauCetiEquiv_heisenbergOp, LinearIsometryEquiv.symm_apply_apply] using hMN y)
      (he.toTauCetiEquiv v)

/-- Uniqueness of the invariant form, a form of Schur's lemma for the Heisenberg representation. Let
W be a locally compact, second countable abelian group with Haar measure μ, and let e be a vacuum
for the bicharacter β of `H` and μ. Let `Model H` be the space of integrable v with v(x) = ∫ v(y)
β(y,x) e(x−y) dμ(y), and let ρ(x) = `heisenbergOp x` send v to z ↦ β(x,z) v(z−x). If B_z (z ∈ Z) are
bounded sesquilinear forms on `Model H`, each z ↦ B_z(v,w) is ν-integrable, and ∫B_z dν is invariant
under all ρ(x), then ∫B_z(v,w) dν = (∫B_z(e,e) dν)·⟨v,w⟩, where ⟨v,w⟩ = ∫ conj(v) w dμ. -/
lemma integral_form_eq_mul_modelInner [LocallyCompactSpace W] {Z : Type*} {m : MeasurableSpace Z}
    {ν : Measure Z} (B : Z → Model H →L⋆[ℂ] Model H →L[ℂ] ℂ)
    (hB_int : ∀ v w : Model H, Integrable (fun z : Z ↦ B z v w) ν)
    (hB_inv : ∀ (x : W) (f g : Model H),
      ∫ z : Z, B z (heisenbergOp x f) (heisenbergOp x g) ∂ν = ∫ z : Z, B z f g ∂ν)
    (v w : Model H) :
    ∫ z : Z, B z v w ∂ν = (∫ z : Z, B z vacElem vacElem ∂ν) * modelInner v w := by
  let B' (z : Z) :=
    (ContinuousLinearMap.precomp ℂ he.symmTauCetiCLM).comp ((B z).comp he.symmTauCetiCLM)
  have hB'_apply (z : Z) (u₁ u₂) :
      B' z u₁ u₂ = B z (he.toTauCetiEquiv.symm u₁) (he.toTauCetiEquiv.symm u₂) := rfl
  simpa only [hB'_apply, ← toTauCetiEquiv_vacElem, LinearIsometryEquiv.symm_apply_apply,
    modelInner_eq_innerSL] using TauCeti.ReproducingModel.integral_form_eq_mul_innerSL B'
    (fun u₁ u₂ ↦ by simpa only [hB'_apply] using hB_int _ _)
    (fun x f g ↦ by simpa only [hB'_apply, symm_heisenbergRep] using hB_inv x _ _)
    (he.toTauCetiEquiv v) (he.toTauCetiEquiv w)

end IsVacuum

end New.Heisenberg

end Model

end
