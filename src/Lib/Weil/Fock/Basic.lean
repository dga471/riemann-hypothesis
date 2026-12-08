module

import TauCeti.Analysis.HeisenbergModel.Fock.Differentiability
import TauCeti.Analysis.HeisenbergModel.Fock.PolynomialVector
import TauCeti.Analysis.HeisenbergModel.Fock.Tensor
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Topology.Separation.CompletelyRegular
public import TauCeti.Topology.Instances.Matrix -- shake: keep (needed public by an exposed definition)
public import Lib.General.LinearAlgebra.HermitianMatrices
public import Lib.Weil.Construction.WeilOperators
public import Lib.General.Analysis.GaussianIntegral
import Lib.Base

/-!
# The Fock model of the Weil representation of U(ε) at a real place

For signs ε : ι → {±1}, this file builds the Fock model of the Weil representation of the unitary
group U(ε) = `New.USign` ε. The polynomial vectors v_P(x) = P(ζ(x)) exp(−|x|²/2), where ζ =
`New.Fock.holomorphicCoord` ε conjugates the positive coordinates, lie in the Fock space. Products
along splittings of the coordinates and over real places are compatible with polynomial vectors.

## Main definitions and results

* `New.Fock.realMultiplier`, `New.Fock.norm_realMultiplier_le`: the multiplier of the Weil
  representation, the conjugate of the negative minor, is bounded by ‖u‖^{|ι|}.
* `New.Fock.realAction`: the unitary group `U(ε)` acts on the datum in the sense of
  `New.Heisenberg.MultiplierAction`, with multiplier `New.Fock.realMultiplier` (the conjugate
  determinant of the negative block) and cocycle `1`.
* `New.Fock.fockSpace`, `New.Fock.realWeil`, `New.Fock.realHeisenbergOp`, `New.Fock.vacVector`,
  `New.Fock.fockInner`: the space, the Weil representation of U(ε), the Heisenberg action, the
  vacuum, the inner product.
* `New.Fock.polyVector`: the vector v_P(x) = P(ζ(x)) exp(−|x|²/2) of a polynomial P. It lies in the
  Fock space because derivatives of the Heisenberg action on the vacuum produce all polynomials.
* `New.Fock.polyVector_injective`: P ↦ v_P is injective.
* `New.Fock.piTensor`: the product of a family indexed by `T` (the real places), a vector on
  `T × ι`; it is compatible with polynomials and inner products.
* `New.Fock.blockU`, `New.Fock.realWeil_piTensor`: block diagonal unitary matrices act factor by
  factor.

Notions from other files:
* `New.Heisenberg`: A continuous function β on W × W, W a topological abelian group, with values of
  modulus one, multiplicative in each variable, and β(x,x) = 1.
* `New.Fock.normalizedVolume`: Lebesgue measure on `ι → ℂ` divided by `π ^ card ι`.
* `New.principalMinor`: the determinant of the block of a square matrix on the indices that
  satisfy a condition.
* `New.Heisenberg.IsVacuum.modelSubmodule`: The complex subspace of integrable functions v on W
  satisfying the reproducing identity v(x) = ∫ v(y) β(y,x) e(x−y) dμ(y) for every x, where β is the
  bicharacter, e the vacuum and μ the measure.

## Relation to the literature

Known; see `Lib.Weil.Fock.OscillatorPair` for sources.
-/

@[expose] public section

noncomputable section

/-!
## The real Heisenberg datum and creation and annihilation operators

* `New.Fock.realHeisenberg`, `New.Fock.realVac`: the bicharacter β(x,y) = exp(i Im y*εx) on ℂ^ι and
  the Gaussian exp(−|x|²/2).
* `New.Fock.posProj`, `New.Fock.holomorphicCoord`: the projection on the coordinates of sign +1, and
  the map that conjugates these coordinates.
* `New.Fock.raiseOp`, `New.Fock.lowerOp`, `New.Fock.glOp`: the operators A_a, B_b on polynomials
  (one multiplies by the variable, the other differentiates, according to the sign) and A_a B_b.
-/

section FockBasic

open Matrix Complex MvPolynomial

namespace New.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ι → ℤˣ) (x : ι → ℂ) (a b : ι)

/-- For signs ε, the Heisenberg datum on ℂ^ι given by the continuous unit-modulus bicharacter
β(x,y) = exp((y*εx − x*εy)/2) = exp(i Im y*εx). -/
def realHeisenberg : Heisenberg (ι → ℂ) where
  β x y := Complex.exp ((star y ⬝ᵥ signMatrix ε *ᵥ x - star x ⬝ᵥ signMatrix ε *ᵥ y) / 2)
  add_left x x' y := by
    simp [← exp_add, mulVec_add]
    grind
  add_right x y y' := by
    simp [← exp_add, mulVec_add]
    grind
  self_eq_one x := by simp
  norm_eq_one x y := by
    -- The exponent is purely imaginary.
    simp [signMatrix, dotProduct, mulVec_diagonal, norm_exp, Finset.sum_add_distrib, sub_eq_zero]
    grind
  cont := by fun_prop

/-- The function on ℂ^ι sending x to exp(−|x|²/2). -/
def realVac : ℂ := Complex.exp (-(star x ⬝ᵥ x) / 2)

omit [DecidableEq ι] in
/-- The real vacuum has modulus `exp (-|x|² / 2)`. -/
lemma _root_.New.norm_realVac (y : ι → ℂ) :
    ‖realVac y‖ = Real.exp (-(∑ i : ι, ‖y i‖ ^ 2) / 2) := by
  rw [realVac, star_dotProduct_self_eq_sum, Complex.norm_exp]
  norm_cast

/-- The diagonal complex matrix P₊ with entry 1 where ε_i = 1 and 0 elsewhere; for −ε it is the
projection P₋ on the negative coordinates. -/
def posProj : Matrix ι ι ℂ := diagonal fun i ↦ if ε i = 1 then 1 else 0

/-- For signs ε and x in ℂ^ι, the vector whose i-th coordinate is the conjugate of xᵢ if εᵢ = 1
and xᵢ otherwise. -/
def holomorphicCoord : (ι → ℂ) →L[ℝ] ι → ℂ :=
  (1 +
    mulVecBilin ℝ ℝ (posProj ε) * ((starL' ℝ).toLinearEquiv.toLinearMap - 1)).toContinuousLinearMap

lemma holomorphicCoord_eq : holomorphicCoord ε x = fun i : ι ↦
  if ε i = 1 then star x i else x i := by
  aesop (add simp [holomorphicCoord, posProj]) (add simp mulVec_diagonal)

/-- For signs ε and index a, the linear operator on complex polynomials: multiplication by X_a
if ε_a = 1, otherwise −∂/∂X_a. -/
def raiseOp : MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial ι ℂ :=
  if ε a = 1 then .mulLeft ℂ (X a) else -(pderiv a).toLinearMap

/-- For signs ε and index a, the linear operator on complex polynomials: ∂/∂X_a if ε_a = 1,
otherwise multiplication by X_a. -/
def lowerOp : MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial ι ℂ :=
  if ε a = 1 then (pderiv a).toLinearMap else LinearMap.mulLeft ℂ (X a)

/-- For signs ε and indices a, b, the composite A_a∘B_b on polynomials, with A_a = X_a or −∂_a and
B_b = ∂_b or X_b according as the sign is positive or negative. -/
def glOp : MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial ι ℂ := raiseOp ε a * lowerOp ε b

/-- For signs ε, the complex-linear map from ι×ι matrices to operators on polynomials, u ↦
Σ_{a,b} u_{ab} A_a B_b. It is the derivative of the Weil representation on polynomial vectors
(`New.Fock.hasDerivAt_realWeil`). -/
def weilDeriv : Matrix ι ι ℂ →ₗ[ℂ] MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial ι ℂ :=
  ∑ a : ι, ∑ b : ι, (entryLinearMap ℂ ℂ a b).smulRight (glOp ε a b)

/-- For signs ε and x in ℂ^ι, the operator Σᵢ (conj(ζᵢ(x))·Xᵢ − ζᵢ(x)·∂/∂Xᵢ) on complex
polynomials, where ζ = `holomorphicCoord ε`, written through `raiseOp` and `lowerOp`. It is the
derivative dρ(x) of the Heisenberg action on polynomial vectors
(`New.Fock.hasDerivAt_realHeisenbergOp`). -/
def heisenbergDeriv : MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial ι ℂ :=
  ∑ i : ι, (x i • raiseOp ε i - star (x i * ε i) • lowerOp ε i)

end New.Fock

end FockBasic

/-!
## Positive and negative projections and the real multiplier

Matrix facts for the unitary group U(ε) = `New.USign` ε of the diagonal matrix of signs ε.
P₊ = `New.Fock.posProj` ε is the projection on the positive coordinates, and P₋ = 1 − P₊ the
projection on the negative coordinates.

* `New.Fock.signMatrix_eq_posProj_sub`: the matrix of signs is P₊ − P₋.
* `New.Fock.principalMinor_sign_eq_det`: the minor on the negative indices is det(P₊ + P₋u).
* `New.Fock.norm_realMultiplier_le`: the multiplier, the conjugate of that minor, is at most
  ‖u‖^{|ι|}.
-/

section FockSignProjections

open Matrix Fintype Norms.L2Operator

namespace New.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} (u : USign ε)

attribute [simp] conjTranspose_signMatrix

omit [Fintype ι] in
theorem signMatrix_eq_posProj_sub : signMatrix ε = posProj ε - (1 - posProj ε) := by
  -- Both sides are diagonal; compare the entries where εᵢ = 1 and where εᵢ = -1.
  rw [signMatrix, posProj, ← diagonal_one, diagonal_sub, diagonal_sub]
  congr 1
  funext i
  rcases Int.units_eq_one_or (ε i) with h_sign | h_sign <;> simp [h_sign]

/-- The principal minor of a matrix u on the indices of sign −1 is det(P₊ + P₋u), where
P₋ = 1 − P₊. -/
theorem principalMinor_sign_eq_det (u : Matrix ι ι ℂ) :
    principalMinor u (ε · = -1) = (posProj ε + (1 - posProj ε) * u).det := by
  -- The minor is `det (1 - D * (1 - u))`, with `D` the projection on the negative indices;
  -- since `D = 1 - P₊`, this matrix is `P₊ + (1 - P₊) * u`.
  have h_neg_proj : diagonal (fun i : ι ↦ if ε i = -1 then (1 : ℂ) else 0) = 1 - posProj ε := by
    ext i j
    rcases Int.units_eq_one_or (ε i) with h_sign | h_sign <;>
      simp [posProj, diagonal_apply, Matrix.one_apply, h_sign]
  rw [principalMinor_eq_det, h_neg_proj]
  congr 1
  noncomm_ring

/-- For u in the unitary group U(ε), the complex conjugate of the determinant of the block of u on
the indices of sign −1. -/
noncomputable def realMultiplier : ℂ := starRingEnd ℂ (principalMinor u (ε · = -1))

/-- For u in the unitary group U(ε), the multiplier `realMultiplier u` has modulus at most
‖u‖^{|ι|}, where ‖u‖ is the operator norm of the matrix of u. -/
theorem norm_realMultiplier_le : ‖realMultiplier u‖ ≤ ‖u.val.val‖ ^ card ι := by
  have h_minor : ‖realMultiplier u‖ ≤ ‖u.val.val‖ ^ card {i // ε i = -1} := by
    simpa only [realMultiplier, RCLike.norm_conj] using norm_principalMinor_le_pow
  -- the exponent may be raised, since `1 ≤ ‖u‖` when `ι` is nonempty
  refine h_minor.trans ?_
  cases isEmpty_or_nonempty ι
  · simp
  · exact pow_le_pow_right₀ (U.one_le_norm u) (card_subtype_le _)

end New.Fock

end FockSignProjections

/-!
## The Gaussian vacuum

* `New.Fock.beta_mul_realVac`: the translated Gaussian is the reproducing kernel `exp (ζ(y)* ζ(x))`
  times two Gaussians, where `ζ = New.Fock.holomorphicCoord ε` conjugates the positive coordinates.
* `New.Fock.isVacuum_realVac`: the Gaussian is a vacuum for the real Heisenberg datum.
-/

section FockVacuum

open MeasureTheory Matrix Complex ComplexOrder Finset MvPolynomial

namespace New.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

omit [DecidableEq ι] in
private theorem gaussian_eq_realVac : TauCeti.Fock.gaussian ι = realVac :=
  funext fun x ↦ TauCeti.Fock.gaussian_eq_exp_star_dotProduct x

private theorem heisenbergDatum_apply_eq_beta (x y : ι → ℂ) :
    TauCeti.Fock.heisenbergDatum ε x y = (realHeisenberg ε).β x y := by
  simp only [TauCeti.Fock.heisenbergDatum_apply, TauCeti.Fock.signMatrix_eq_diagonal,
    realHeisenberg, signMatrix]

/-- For the Gaussian e and the real bicharacter β of signs ε, β(y,x) e(x − y) = e(x) e(y)
exp(conj ζ(y) · ζ(x)), with ζ = `New.Fock.holomorphicCoord` ε the holomorphic coordinates. -/
lemma beta_mul_realVac (x y : ι → ℂ) :
    (realHeisenberg ε).β y x * realVac (x - y) =
      realVac x * realVac y * exp (star (holomorphicCoord ε y) ⬝ᵥ holomorphicCoord ε x) := by
  simpa only [heisenbergDatum_apply_eq_beta, gaussian_eq_realVac, holomorphicCoord_eq,
    TauCeti.Fock.holomorphicCoord_apply, dotProduct, Pi.star_apply, Complex.star_def] using
    TauCeti.Fock.heisenbergDatum_mul_gaussian (ε := ε) x y

private theorem measure_eq_normalizedVolume (ι : Type*) [Fintype ι] :
    TauCeti.Fock.measure ι = normalizedVolume ι := by
  rw [TauCeti.Fock.measure_def, normalizedVolume, ← Measure.coe_nnreal_smul,
    ← ENNReal.ofReal_coe_nnreal]
  congr 2
  simp

omit [DecidableEq ι] in
/-- For every real C, the function u ↦ exp(C‖u‖) exp(−|u|²/2) on ℂ^ι, with ‖u‖ the maximum norm
and |u| the Euclidean norm, is integrable for the normalised Lebesgue measure
`New.Fock.normalizedVolume`. -/
lemma integrable_exp_mul_realVac (C : ℝ) :
    Integrable (fun u : ι → ℂ ↦ Real.exp (C * ‖u‖) * ‖realVac u‖) (normalizedVolume ι) := by
  simpa only [gaussian_eq_realVac, measure_eq_normalizedVolume] using
    TauCeti.Fock.integrable_exp_mul_norm_gaussian (ι := ι) C

/-- The Gaussian `New.Fock.realVac` is a vacuum for the Heisenberg datum `New.Fock.realHeisenberg ε`
and the normalised measure `New.Fock.normalizedVolume`. -/
instance isVacuum_realVac : (realHeisenberg ε).IsVacuum (normalizedVolume ι) realVac := by
  have h := TauCeti.Fock.isVacuum_gaussian (ε := ε)
  rw [measure_eq_normalizedVolume, gaussian_eq_realVac] at h
  exact
    { cont := h.continuous
      apply_zero := h.apply_zero
      apply_neg := h.apply_neg
      conj_apply := h.conj_apply
      integrable := h.integrable
      twisted_conv := fun y x ↦ by
        simpa only [heisenbergDatum_apply_eq_beta] using h.integral_mul_apply y x }

/-- For signs `ε` and `y : ι → ℂ`, `holomorphicCoord ε y` preserves both the sup norm
and every coordinate norm. -/
@[simp]
lemma norm_holomorphicCoord (y : ι → ℂ) : ‖holomorphicCoord ε y‖ = ‖y‖ ∧ ∀ i : ι,
  ‖holomorphicCoord ε y i‖ = ‖y i‖ := by
  simp [norm, apply_ite, holomorphicCoord_eq]

private theorem holomorphicCoord_eq_tauCeti (x : ι → ℂ) :
    holomorphicCoord ε x = TauCeti.Fock.holomorphicCoord ε x := by
  ext i
  simp [holomorphicCoord_eq, TauCeti.Fock.holomorphicCoord_apply]

end New.Fock

end FockVacuum

namespace New.Fock

/-!
## Unitary action on the real Heisenberg datum and sums of data

* `New.Fock.realCoordSum`: a splitting of the index set splits the datum and the Gaussian.
* `New.Fock.realAction`: the unitary group U(ε) acts on the datum, with multiplier
  `New.Fock.realMultiplier` and trivial cocycle; the cocycle identity is
  `New.Fock.realMultiplier_mul_integral_eq_one`, a Gaussian integral on ℂ^ι × ℂ^ι.
-/

section FockAction

open MeasureTheory Matrix Complex ComplexOrder U

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a bijection e : ι₁ ⊕ ι₂ ≃ ι with ε ∘ e = ε₁ ⊕ᵥ ε₂ (hypothesis he), the isomorphism
ℂ^ι₁ × ℂ^ι₂ ≅ ℂ^ι under which β of ε and the Gaussian are the products of those of ε₁, ε₂, packaged
as the structure `(realHeisenberg ε).OrthogonalSum`. -/
def realCoordSum {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {ε : ι → ℤˣ} {ε₁ : ι₁ → ℤˣ} {ε₂ : ι₂ → ℤˣ} {e : ι₁ ⊕ ι₂ ≃ ι} (he : ε ∘ e = ε₁ ⊕ᵥ ε₂) :
    (realHeisenberg ε).OrthogonalSum (realHeisenberg ε₁) (realHeisenberg ε₂) realVac where
  equiv :=
    { (LinearEquiv.funCongrLeft ℂ ℂ e ≪≫ₗ LinearEquiv.sumArrowLequivProdArrow
      ι₁ ι₂ (ℂ) (ℂ)).symm.toContinuousLinearEquiv with toFun x := (x.1 ⊕ᵥ x.2) ∘ e.symm }
  -- Both exponents are sums over `ι`, which split along `e` into sums over `ι₁` and `ι₂`.
  beta_equiv := by
    simp_all [← exp_add, ← e.sum_comp, funext_iff, dotProduct, signMatrix, realHeisenberg,
      mulVec_diagonal]
    grind
  vac_equiv := by
    simp [← exp_add, ← e.sum_comp, dotProduct, realVac]
    grind

@[simp]
lemma unitary_smul_eq_mulVec {ε : ι → ℤˣ} (g : USign ε) (x : ι → ℂ) : g • x = g.val.val *ᵥ x := rfl

private def toTauCetiU {ε : ι → ℤˣ} : USign ε ≃* TauCeti.Fock.unitaryGroup ε where
  toFun u := ⟨u.1, by
    change u.1 ∈ Matrix.unitaryGroupOf (TauCeti.Fock.signMatrix ε)
    rw [TauCeti.Fock.signMatrix_eq_diagonal]
    exact u.2⟩
  invFun u := ⟨u.1, by
    change u.1 ∈ Matrix.unitaryGroupOf (signMatrix ε)
    have h := u.2
    change u.1 ∈ Matrix.unitaryGroupOf (TauCeti.Fock.signMatrix ε) at h
    rw [TauCeti.Fock.signMatrix_eq_diagonal] at h
    exact h⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private lemma toTauCetiU_coe {ε : ι → ℤˣ} (u : USign ε) :
    (toTauCetiU u : GL ι ℂ) = (u : GL ι ℂ) := rfl

private lemma negBlock_det_eq_principalMinor {ε : ι → ℤˣ} (x : Matrix ι ι ℂ) :
    (TauCeti.Fock.negBlock ε x).det = principalMinor x (ε · = -1) := by
  congr 1; ext i j; exact TauCeti.Fock.negBlock_apply (ε := ε) x i j

/-- The cocycle identity for the multiplier `realMultiplier`: for g and h in U(ε), the product
`realMultiplier g * realMultiplier h * realMultiplier (g * h)⁻¹` times the double integral
∫∫ e(h x) e(g h y) β(x, y) e(x + y) dx dy is 1. Here e is the Gaussian `New.Fock.realVac`, β the
bicharacter of `New.Fock.realHeisenberg` ε, and both integrals are for `New.Fock.normalizedVolume`;
the double integral is a Gaussian integral on `ℂ^ι × ℂ^ι`. -/
lemma realMultiplier_mul_integral_eq_one {ε : ι → ℤˣ} (g h : USign ε) :
    realMultiplier g * realMultiplier h * realMultiplier (g * h)⁻¹ *
      ∫ x : ι → ℂ, ∫ y : ι → ℂ, realVac (h • x) * realVac ((g * h) • y) * (realHeisenberg ε).β x y *
        realVac (x + y) ∂normalizedVolume ι ∂normalizedVolume ι = 1 := by
  simpa only [TauCeti.HeisenbergDatum.Multiplier.cocycle_def, TauCeti.Fock.multiplier_apply,
    negBlock_det_eq_principalMinor, gaussian_eq_realVac, TauCeti.Fock.smul_def,
    heisenbergDatum_apply_eq_beta, measure_eq_normalizedVolume, unitary_smul_eq_mulVec,
    realMultiplier, Subgroup.coe_mul, Subgroup.coe_inv, toTauCetiU_coe] using
    TauCeti.Fock.cocycle_multiplier (ε := ε) (toTauCetiU g) (toTauCetiU h)

/-- The linear action of the unitary group `U(ε)` on `ℂ^ι` preserves the bicharacter of
`New.Fock.realHeisenberg ε` and the measure. Its multiplier is `New.Fock.realMultiplier g`, the
conjugate of the determinant of the negative block of `g`, and its cocycle is trivial. -/
def realAction (ε : ι → ℤˣ) :
    (realHeisenberg ε).MultiplierAction (normalizedVolume ι) realVac (USign ε) where
  beta_smul := by simp [↓form_mulVec_mulVec, realHeisenberg]
  measurePreserving g :=
    ⟨by fun_prop, by simp [TauCeti.map_mulVec_addHaar_eq_smul g.val.det_ne_zero]⟩
  Δ := realMultiplier
  continuous_delta := by fun_prop [realMultiplier]
  Δ_one := by simp [realMultiplier]
  Δ_inv := by simp [↓principalMinor_coe_inv, realMultiplier]
  cocycle := realMultiplier_mul_integral_eq_one

end FockAction

/-!
## Fock space and polynomial vectors

* `New.Fock.fockSpace`, `New.Fock.realWeil`, `New.Fock.realHeisenbergOp`, `New.Fock.vacVector`,
  `New.Fock.fockInner`: the Fock space, the Weil representation of U(ε) and the Heisenberg action
  on it, the vacuum, the inner product.
* `New.Fock.polyVector`, `New.Fock.polyVector_injective`: the vector v_P of a polynomial P, and
  P ↦ v_P is injective.
* `New.Fock.hasDerivAt_realHeisenbergOp`: the derivative of t ↦ `New.Fock.realHeisenbergOp`(tv)v_P
  at 0 is v_Q, where Q is `New.Fock.heisenbergDeriv` ε v P.
-/

section FockSpace

open Complex MvPolynomial Heisenberg IsVacuum Finset Int

variable {ι : Type _} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

/-! ### The Fock space and its operators -/

/-- The Fock space: integrable functions c on ℂ^ι with c(x) = ∫ c(y)β(y,x)e(x−y) dy, under the L¹
norm. Here β is the bicharacter of `New.Fock.realHeisenberg` ε and e is the Gaussian
exp(−|x|²/2). -/
abbrev fockSpace (ε : ι → ℤˣ) : Type _ := Model (realHeisenberg (ι := ι) ε)

/-- The Weil representation of U(ε) on the Fock space 𝓕: u sends c to Δ(u) ∫ c(y) ρ(uy) e dy, where
ρ is the Heisenberg action `New.Fock.realHeisenbergOp`, e is the Gaussian and Δ is the multiplier of
`New.Fock.realAction`. -/
abbrev realWeil : USign ε →* fockSpace ε →L[ℂ] fockSpace ε := weilRep (realAction ε)

/-- For x in ℂ^ι, the Heisenberg operator on the Fock space 𝓕 sending c to z ↦ β(x,z) c(z − x),
where β is the bicharacter of `New.Fock.realHeisenberg` ε. -/
abbrev realHeisenbergOp (x : ι → ℂ) : fockSpace ε →L[ℂ] fockSpace ε := heisenbergOp x

/-- The Gaussian exp(−|x|²/2) regarded as an element of the Fock space. -/
abbrev vacVector : fockSpace ε := vacElem

/-- The bounded sesquilinear form on the Fock space, conjugate-linear in the first variable:
(c, c′) ↦ ∫ c̄ c′ for the measure `New.Fock.normalizedVolume`. -/
abbrev fockInner : fockSpace ε →L⋆[ℂ] fockSpace ε →L[ℂ] ℂ := modelInner

/-! ### Bridge to `TauCeti.Fock.FockSpace` -/

private def fockEquiv : fockSpace ε ≃ₗᵢ[ℂ] TauCeti.Fock.FockSpace ε where
  toFun v := TauCeti.ReproducingModel.mk v.1
    (by rw [measure_eq_normalizedVolume]; exact v.2.1)
    (fun x ↦ by
      simpa only [measure_eq_normalizedVolume, heisenbergDatum_apply_eq_beta, gaussian_eq_realVac]
        using v.2.2 x)
  invFun w := ⟨w, by rw [← measure_eq_normalizedVolume]; exact w.integrable, fun x ↦ by
    simpa only [measure_eq_normalizedVolume, heisenbergDatum_apply_eq_beta, gaussian_eq_realVac]
      using w.integral_mul_kernel x⟩
  left_inv v := Subtype.ext <| funext fun x ↦ TauCeti.ReproducingModel.mk_apply ..
  right_inv w := TauCeti.ReproducingModel.ext fun x ↦ TauCeti.ReproducingModel.mk_apply ..
  map_add' u v := TauCeti.ReproducingModel.ext fun x ↦ by
    simp only [TauCeti.ReproducingModel.add_apply, TauCeti.ReproducingModel.mk_apply]; rfl
  map_smul' c v := TauCeti.ReproducingModel.ext fun x ↦ by
    simp only [RingHom.id_apply, TauCeti.ReproducingModel.smul_apply,
      TauCeti.ReproducingModel.mk_apply]; rfl
  norm_map' v := by
    rw [TauCeti.ReproducingModel.norm_eq_integral_norm]
    refine (MeasureTheory.integral_congr_ae (g := fun x ↦ ‖v.1 x‖)
      (.of_forall fun x ↦ congrArg norm (TauCeti.ReproducingModel.mk_apply ..))).trans ?_
    rw [measure_eq_normalizedVolume, norm_eq_integral_norm]

private lemma fockEquiv_apply (v : fockSpace ε) (x : ι → ℂ) : fockEquiv v x = v x :=
  TauCeti.ReproducingModel.mk_apply ..

private lemma fockEquiv_symm_apply (w : TauCeti.Fock.FockSpace ε) (x : ι → ℂ) :
    (fockEquiv (ε := ε)).symm w x = w x := rfl

private lemma fockEquiv_vacVector :
    fockEquiv (vacVector : fockSpace ε) = TauCeti.ReproducingModel.vacuum :=
  TauCeti.ReproducingModel.ext fun x ↦ by
    rw [fockEquiv_apply, TauCeti.ReproducingModel.vacuum_apply, gaussian_eq_realVac]; rfl

private lemma fockEquiv_realHeisenbergOp (x : ι → ℂ) (v : fockSpace ε) :
    fockEquiv (realHeisenbergOp x v) = TauCeti.ReproducingModel.heisenbergRep x (fockEquiv v) :=
  TauCeti.ReproducingModel.ext fun y ↦ by
    rw [fockEquiv_apply, TauCeti.ReproducingModel.heisenbergRep_apply, fockEquiv_apply,
      heisenbergDatum_apply_eq_beta]
    exact heisenbergOp_apply y v x

private lemma fockInner_eq_innerSL (u v : fockSpace ε) :
    fockInner u v = TauCeti.ReproducingModel.innerSL (fockEquiv u) (fockEquiv v) := by
  rw [TauCeti.ReproducingModel.innerSL_apply]
  simp_rw [fockEquiv_apply]
  rw [measure_eq_normalizedVolume]
  rfl

private lemma fockEquiv_realWeil (u : USign ε) (v : fockSpace ε) :
    fockEquiv (realWeil u v) = TauCeti.Fock.weilRep ε (toTauCetiU u) (fockEquiv v) := by
  refine TauCeti.ReproducingModel.ext fun x ↦ ?_
  rw [fockEquiv_apply, TauCeti.ReproducingModel.weilRep_apply, TauCeti.Fock.multiplier_apply,
    negBlock_det_eq_principalMinor, toTauCetiU_coe]
  simp_rw [fockEquiv_apply, heisenbergDatum_apply_eq_beta, gaussian_eq_realVac,
    TauCeti.Fock.smul_def, toTauCetiU_coe]
  rw [measure_eq_normalizedVolume]
  simp [realWeil, weilRep, realAction, integrated_apply_eq_integral, realMultiplier,
    unitary_smul_eq_mulVec]

/-! ### Differentiating the Heisenberg action -/

/-- Let f(z, y) = (f₁, f₂) in ℂ^ι × ℂ be jointly continuous in z in the finite-dimensional space E
and y = (s, x) in ℂ × ℂ^ι, holomorphic in z, with f₁ and f₂ homogeneous in y of degrees 1 and 2 for
real scalars, and let a in E satisfy f(a, (s, x)) = (ζ(x), −|x|²/2), ζ = `New.Fock.holomorphicCoord`
ε. Then the Fock-space-valued integral ∫ P(f₁) exp(f₂) `New.Fock.realHeisenbergOp`(x)
`New.Fock.vacVector` dx, with f at (z, (1, x)) and for `New.Fock.normalizedVolume` (Lebesgue measure
divided by π^card ι), is complex differentiable in z at a. -/
lemma differentiableAt_integral_smul_realHeisenbergOp (ε : ι → ℤˣ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (P : MvPolynomial ι ℂ)
    (f : E → ℂ × (ι → ℂ) → (ι → ℂ) × ℂ) {a : E}
    (hf_diff : ∀ y : ℂ × (ι → ℂ), Differentiable ℂ fun z : E ↦ f z y)
    (hf_cont : Continuous f.uncurry)
    (hf_base : ∀ y : ℂ × (ι → ℂ), f a y = (holomorphicCoord ε y.2, -(star y.2 ⬝ᵥ y.2) / 2))
    (hf_homog : ∀ (z : E) (r : ℝ) (y : ℂ × (ι → ℂ)),
      f z (r • y) = (r • (f z y).1, r ^ 2 • (f z y).2)) :
    DifferentiableAt ℂ
      (fun z : E ↦
        ∫ x : ι → ℂ, (eval (f z (1, x)).1 P * exp (f z (1, x)).2) •
          realHeisenbergOp x (vacVector : fockSpace ε) ∂normalizedVolume ι)
      a := by
  have h_an := (TauCeti.Fock.analyticAt_integral_smul_heisenbergRep (ε := ε) P f hf_diff hf_cont
    (fun y ↦ by
      rw [hf_base y, holomorphicCoord_eq_tauCeti, star_dotProduct_self_eq_sum]
      simp)
    hf_homog).differentiableAt
  refine ((fockEquiv (ε := ε)).symm.toContinuousLinearEquiv.differentiableAt.comp a h_an
    ).congr_of_eventuallyEq (.of_forall fun z ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [← (fockEquiv (ε := ε)).symm.toContinuousLinearEquiv.integral_comp_comm]
  have h_eq : ∀ x : ι → ℂ,
      ((fockEquiv (ε := ε)).symm.toContinuousLinearEquiv
        ((eval (f z (1, x)).1 P * exp (f z (1, x)).2) •
          TauCeti.ReproducingModel.heisenbergRep x (TauCeti.ReproducingModel.vacuum :
            TauCeti.Fock.FockSpace ε))) =
      (eval (f z (1, x)).1 P * exp (f z (1, x)).2) •
        realHeisenbergOp x (vacVector : fockSpace ε) := fun x ↦ by
    change (fockEquiv (ε := ε)).symm _ = _
    rw [map_smul, ← fockEquiv_vacVector, ← fockEquiv_realHeisenbergOp,
      LinearIsometryEquiv.symm_apply_apply]
  simp_rw [h_eq]
  rw [measure_eq_normalizedVolume]

/-! ### The polynomial vectors -/

/-- The linear map P ↦ v_P from complex polynomials to the Fock space, v_P(x) = P(ζ(x))exp(−|x|²/2),
where ζ(x)_i is x̄_i at positive and x_i at negative coordinates. -/
def polyVector (ε : ι → ℤˣ) : MvPolynomial ι ℂ →ₗ[ℂ] fockSpace ε :=
  LinearMap.codRestrict (modelSubmodule (realHeisenberg ε))
    (LinearMap.pi fun x ↦ (aeval (holomorphicCoord ε x)).toLinearMap.smulRight (realVac x))
    fun P ↦ by
      convert ((fockEquiv (ε := ε)).symm (TauCeti.Fock.polyVector ε P)).property
      ext x
      simp [fockEquiv_symm_apply, TauCeti.Fock.polyVector_apply, holomorphicCoord_eq_tauCeti,
        gaussian_eq_realVac]

instance : Coe (MvPolynomial ι ℂ) (fockSpace ε) := ⟨polyVector ε⟩

/-- The Fock vector v_P = `polyVector ε P` of a complex polynomial P in the variables ι is the
function x ↦ P(ζ(x))·exp(−|x|²/2) on ℂ^ι, where ζ(x) = `holomorphicCoord ε x` has i-th coordinate
x̄ᵢ if εᵢ = 1 and xᵢ otherwise, and exp(−|x|²/2) is `realVac x`. -/
@[simp]
lemma polyVector_apply (P : MvPolynomial ι ℂ) (x : ι → ℂ) :
    polyVector ε P x = eval (holomorphicCoord ε x) P * realVac x :=
  rfl

private lemma fockEquiv_polyVector (P : MvPolynomial ι ℂ) :
    fockEquiv (polyVector ε P) = TauCeti.Fock.polyVector ε P :=
  TauCeti.ReproducingModel.ext fun x ↦ by
    rw [fockEquiv_apply, polyVector_apply, TauCeti.Fock.polyVector_apply,
      holomorphicCoord_eq_tauCeti, gaussian_eq_realVac]

@[simp]
lemma polyVector_one : polyVector ε 1 = vacVector := by
  ext x
  simp [polyVector_apply, vacVector]

/-- For v in ℂ^ι and a polynomial P with Fock vector v_P = `New.Fock.polyVector` ε P, the curve
t ↦ `New.Fock.realHeisenbergOp`(tv)v_P (t real) has derivative at t = 0 equal to the Fock vector of
the polynomial `New.Fock.heisenbergDeriv` ε v P = Σᵢ (conj(ζᵢ(v))·XᵢP − ζᵢ(v)·∂P/∂Xᵢ), where
ζ = `holomorphicCoord ε`. Here `realHeisenbergOp x` is the Heisenberg operator on the Fock space
sending c to z ↦ β(x,z)c(z − x), with β the bicharacter of `realHeisenberg ε`. -/
lemma hasDerivAt_realHeisenbergOp (v : ι → ℂ) (P : MvPolynomial ι ℂ) :
    HasDerivAt (fun t : ℝ ↦ realHeisenbergOp (t • v) (polyVector ε P)) (heisenbergDeriv ε v P) 0 := by
  have h_hd : heisenbergDeriv ε v P = TauCeti.Fock.heisenbergDeriv ε v P := by
    rw [TauCeti.Fock.heisenbergDeriv_apply]
    simp only [heisenbergDeriv, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases units_eq_one_or (ε i) with h | h <;> simp [raiseOp, lowerOp, h]
  have h := ((fockEquiv (ε := ε)).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars
    ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (TauCeti.Fock.hasDerivAt_heisenbergRep_polyVector v P)
  simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ← fockEquiv_polyVector, ← fockEquiv_realHeisenbergOp, ← h_hd,
    LinearIsometryEquiv.symm_apply_apply] using h

attribute [irreducible] polyVector

/-- The map P ↦ v_P = `New.Fock.polyVector` ε P from polynomials to the Fock space is injective. -/
@[simp]
lemma polyVector_injective : (⇑(polyVector ε)).Injective := fun P Q h ↦
  TauCeti.Fock.polyVector_injective <| by
    simpa only [fockEquiv_polyVector] using congrArg fockEquiv h

end FockSpace

/-!
## Tensor products over coordinate splittings and real places

* `New.Fock.realBoxProd`: the product of two vectors along a splitting `ι₁ ⊕ ι₂ ≃ ι` of the
  coordinates; on polynomial vectors it multiplies the polynomials
  (`New.Fock.realBoxProd_polyVector`).
* `New.Fock.piTensor`: the product of a family of Fock vectors indexed by a finite type `T`, a
  vector on `T × ι`; `New.Fock.blockU` and `New.Fock.realWeil_piTensor`: block diagonal unitary
  matrices act on such products factor by factor.
-/

section FockTensor

open MeasureTheory Matrix Complex MvPolynomial Finset Heisenberg IsVacuum Sum OrthogonalSum Function
  Fintype

variable {ι : Type _} [Fintype ι] [DecidableEq ι] {ε}
  {ι₁ ι₂ T : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype T]
  [DecidableEq T] {ε₁ ε₂} {e : ι₁ ⊕ ι₂ ≃ ι} (he : ε ∘ e = ε₁ ⊕ᵥ ε₂) (u : T → USign ε)
  (v : T → fockSpace ε)

/-- For signs ε : ι → ℤˣ and coordinates split by a bijection e : ι₁ ⊕ ι₂ ≃ ι under which ε becomes
the signs ε₁ : ι₁ → ℤˣ on ι₁ and ε₂ : ι₂ → ℤˣ on ι₂ (`he`), the bounded bilinear map sending two
Fock vectors c₁, c₂ to their external product x ↦ c₁(x ∘ e ∘ inl) c₂(x ∘ e ∘ inr) in the Fock
space of ε. -/
def realBoxProd : fockSpace ε₁ →L[ℂ] fockSpace ε₂ →L[ℂ] fockSpace ε := (realCoordSum he).tmul

/-- The continuous multilinear map sending (for signs ε : ι → ℤˣ) a T-indexed family of Fock vectors
v_τ to the product function x ↦ ∏ v_τ(x_τ) in the Fock space on T × ι. -/
def piTensor :
    ContinuousMultilinearMap ℂ (fun _ : T ↦ fockSpace ε) (fockSpace fun p : T × ι ↦ ε p.2) :=
  MultilinearMap.mkContinuous
    (MultilinearMap.codRestrict
      (MultilinearMap.pi fun x : T × ι → ℂ ↦
        MultilinearMap.compLinearMap (MultilinearMap.mkPiAlgebra ℂ T ℂ) fun τ ↦
          (IsVacuum.valueAt (MeasurableEquiv.curry T ι ℂ x τ)).toLinearMap)
      (IsVacuum.modelSubmodule (realHeisenberg fun p ↦ ε p.2)) fun v ↦ by
        convert ((fockEquiv (ε := fun p : T × ι ↦ ε p.2)).symm
          (TauCeti.Fock.piTensor ε T fun τ ↦ fockEquiv (v τ))).property
        ext x
        simp only [MultilinearMap.pi_apply, MultilinearMap.compLinearMap_apply,
          MultilinearMap.mkPiAlgebra_apply, ContinuousLinearMap.coe_coe, valueAt_apply,
          fockEquiv_symm_apply, TauCeti.Fock.piTensor_apply, fockEquiv_apply]
        rfl)
    1 fun v ↦ by
      calc ‖_‖
          = ‖(fockEquiv (ε := fun p : T × ι ↦ ε p.2)).symm
              (TauCeti.Fock.piTensor ε T fun τ ↦ fockEquiv (v τ))‖ :=
            congrArg norm <| Subtype.ext <| funext fun x ↦ by
              simp only [fockEquiv_symm_apply, TauCeti.Fock.piTensor_apply, fockEquiv_apply]
              rfl
        _ = 1 * ∏ τ, ‖v τ‖ := by
            rw [LinearIsometryEquiv.norm_map, TauCeti.Fock.norm_piTensor, one_mul]
            simp_rw [LinearIsometryEquiv.norm_map]
        _ ≤ 1 * ∏ τ, ‖v τ‖ := le_rfl

@[simp]
lemma piTensor_apply (x : T × ι → ℂ) : piTensor v x = ∏ τ : T, v τ (x ⟨τ, ·⟩) := rfl

private lemma fockEquiv_piTensor (v : T → fockSpace ε) :
    fockEquiv (piTensor v) = TauCeti.Fock.piTensor ε T fun τ ↦ fockEquiv (v τ) :=
  TauCeti.ReproducingModel.ext fun x ↦ by
    simp only [fockEquiv_apply, piTensor_apply, TauCeti.Fock.piTensor_apply]

/-- The product of the Fock vectors of the `P τ` is the Fock vector of their product, `P τ` being
written in the variables of the block `τ`. -/
lemma piTensor_polyVector (P : T → MvPolynomial ι ℂ) :
    piTensor (fun τ : T ↦ polyVector ε (P τ)) = ∏ τ : T, rename (τ, ·) (P τ) :=
  fockEquiv.injective <| by
    simpa only [fockEquiv_piTensor, fockEquiv_polyVector] using
      TauCeti.Fock.piTensor_polyVector (ε := ε) P

lemma fockInner_piTensor (w : T → fockSpace ε) :
    fockInner (piTensor v) (piTensor w) = ∏ τ : T, fockInner (v τ) (w τ) := by
  simpa only [fockInner_eq_innerSL, fockEquiv_piTensor] using
    TauCeti.Fock.innerSL_piTensor (fun τ ↦ fockEquiv (v τ)) (fun τ ↦ fockEquiv (w τ))

/-- The ring homomorphism sending a T-indexed family of complex ι × ι matrices to the block
diagonal matrix with rows and columns indexed by T × ι. -/
abbrev blockMatrix : (T → Matrix ι ι ℂ) →+* Matrix (T × ι) (T × ι) ℂ :=
  (reindexRingEquiv ℂ (Equiv.prodComm ι T)).toRingHom.comp (blockDiagonalRingHom ι T ℂ)

/-- For a family u of elements of the unitary group U(ε) (matrices g with gᴴ diag(ε) g = diag(ε)),
the block diagonal matrix B with blocks u_τ satisfies Bᴴ J B = J for the diagonal sign matrix J
with entry ε_i at (τ, i). -/
lemma blockMatrix_preserves_signMatrix :
    (blockMatrix fun τ : T ↦ (u τ).val.val)ᴴ * signMatrix (fun p : T × ι ↦ ε p.2) *
        blockMatrix (fun τ : T ↦ (u τ).val.val) =
      signMatrix fun p : T × ι ↦ ε p.2 := by
  -- Apply the ring homomorphism `blockMatrix` to the unitarity relations of the blocks.
  have h_blocks : (fun τ : T ↦ (u τ).val.valᴴ * signMatrix ε * (u τ).val.val) =
      fun _ ↦ signMatrix ε := funext fun τ ↦ mem_unitaryGroupOf_iff.1 (u τ).prop
  simpa [blockMatrix, ← submatrix_mul_equiv (e₂ := .prodComm ..), -Equiv.coe_prodComm,
    signMatrix, comp_def] using congrArg blockMatrix h_blocks

attribute [local simp] signMatrix in
/-- The homomorphism from U(ε)^T to the unitary group of the signs (τ, i) ↦ ε_i on T × ι, by
block diagonal matrices. -/
@[simps! apply_coe_val]
def blockU : (T → USign ε) →* USign fun p : T × ι ↦ ε p.2 :=
  MonoidHom.mk'
    (fun u ↦ U.of IsHermitianInvolution.isUnit (blockMatrix fun τ ↦ u τ)
      (blockMatrix_preserves_signMatrix u))
    fun _ _ ↦ Subtype.ext (Units.ext (map_mul ..))

lemma realMultiplier_blockU : realMultiplier (blockU u) = ∏ τ : T, realMultiplier (u τ) := by
  simp [realMultiplier]

/-- The Weil representation of the block diagonal matrix `New.Fock.blockU` u acts on a product
`New.Fock.piTensor` v factor by factor: each v_τ is sent to `New.Fock.realWeil` (u_τ) v_τ. -/
lemma realWeil_piTensor :
    realWeil (blockU u) (piTensor v) = piTensor fun τ : T ↦ realWeil (u τ) (v τ) := by
  have h_u : toTauCetiU (blockU u) = TauCeti.Fock.blockDiagonalHom T (fun τ ↦ toTauCetiU (u τ)) :=
    Subtype.ext <| Units.ext <| by
      simp [toTauCetiU, blockU, blockMatrix, TauCeti.Fock.val_blockDiagonalHom]
  refine fockEquiv.injective ?_
  simpa only [fockEquiv_realWeil, fockEquiv_piTensor, h_u] using
    TauCeti.Fock.weilRep_piTensor (fun τ ↦ toTauCetiU (u τ)) (fun τ ↦ fockEquiv (v τ))

/-- For the splitting e : ι₁ ⊕ ι₂ ≃ ι and signs ε : ι → ℤˣ, ε₁ : ι₁ → ℤˣ, ε₂ : ι₂ → ℤˣ with ε ∘
e = ε₁ ⊕ᵥ ε₂ (`he`), `New.Fock.realBoxProd` sends the Fock vectors of a polynomial P in the
variables ι₁ and a polynomial Q in the variables ι₂ to the Fock vector of the product of P and Q,
each renamed into the variables ι along e. -/
lemma realBoxProd_polyVector (P : MvPolynomial ι₁ ℂ) (Q : MvPolynomial ι₂ ℂ) :
    realBoxProd he (polyVector ε₁ P) (polyVector ε₂ Q) =
      ↑(rename (e ∘ inl) P * rename (e ∘ inr) Q) := by
  ext x
  have h_sign : (∀ i, ε (e (inl i)) = ε₁ i) ∧ ∀ i, ε (e (inr i)) = ε₂ i := by
    simpa using congrFun he
  -- By `tmul_apply` the left side is a product of values; split the sums over `ι` along `e`, and
  -- the Gaussian factors multiply.
  simp [realBoxProd, reindex_equiv e, h_sign, tmul_apply, holomorphicCoord_eq, realVac, dotProduct,
    comp_def, eval_rename, add_div, exp_add]
  ring!

end FockTensor

end New.Fock

/-- The sign `σ * ε r * ε' c` of the variable in row `r` and column `c`, where `i = (r, c)`. -/
def New.pairSign {R C : Type} (σ : ℤˣ) (ε : R → ℤˣ) (ε' : C → ℤˣ) (i : R × C) : ℤˣ :=
  σ * ε i.1 * ε' i.2

end
