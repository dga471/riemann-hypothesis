module

public import Lib.GLn.SchurModule.Basic
public import Lib.Weil.Fock.Basic
import TauCeti.Analysis.HeisenbergModel.Fock.Fischer
import TauCeti.Analysis.HeisenbergModel.Fock.WeilDerivative

/-!
# Polynomial vectors in Fock space: inner product, density and Weil derivative

The polynomial vectors v_P = `New.Fock.polyVector` ε P lie in the Fock space `New.Fock.fockSpace`
with signs ε. On this space U(ε) acts by the Weil representation ω₀ = `New.Fock.realWeil`.

## Main definitions and results

* `New.Fock.fockMatrixCoeff_raiseOp`, `New.Fock.fockMatrixCoeff_lowerOp`: how the operators
  `New.Fock.raiseOp`, `New.Fock.lowerOp` (multiplication by X_a or differentiation, according to
  the sign ε_a) move across ω₀(u) in a matrix coefficient `New.Fock.fockMatrixCoeff`.
* `New.Fock.fockInner_X_mul`, `New.Fock.fockInner_polyVector`: X_i is adjoint to ∂_i, so ⟨v_P, v_Q⟩
  is the Fischer pairing (P̄(∂)Q)(0).
* `New.Fock.denseRange_polyVector`: the vectors v_P are dense.
* `New.Fock.hasDerivAt_realWeil`: along a curve in U(ε) through 1 with velocity Y, ω₀ has derivative
  v_Q on v_P, where Q = `New.Fock.weilDeriv` ε Y P.

The action of block diagonal isometries on the v_P by substitution is
`New.Fock.realWeil_polyVector_of_mem_blockDiagAlg` in `Lib.Weil.DualPair.WeilAction`.

Notions from other files:
* `New.Fock.vacVector`: The Gaussian exp(−|x|²/2) regarded as an element of the Fock space.
* `New.USign`: For a vector of signs ε, the unitary group U(J) of the diagonal matrix J=diag(ε).

## Relation to the literature

Known; see `Lib.Weil.Fock.OscillatorPair` for sources.
-/

@[expose] public section

namespace New.Fock

/-! ## Bridge to `TauCeti.Fock` -/

section FockBridge

open MeasureTheory ComplexConjugate Matrix Complex Heisenberg.IsVacuum MvPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

omit [Fintype ι] in
private lemma signMatrix_eq : signMatrix ε = TauCeti.Fock.signMatrix ε := by
  rw [TauCeti.Fock.signMatrix_eq_diagonal]; rfl

private def toTauCetiU : USign ε ≃* TauCeti.Fock.unitaryGroup ε where
  toFun u := ⟨u.1, by
    change u.1 ∈ Matrix.unitaryGroupOf (TauCeti.Fock.signMatrix ε)
    rw [← signMatrix_eq]; exact u.2⟩
  invFun u := ⟨u.1, by
    change u.1 ∈ Matrix.unitaryGroupOf (signMatrix ε)
    rw [signMatrix_eq]; exact u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private lemma toTauCetiU_val (u : USign ε) :
    ((toTauCetiU u : GL ι ℂ) : Matrix ι ι ℂ) = ((u : GL ι ℂ) : Matrix ι ι ℂ) := rfl

private lemma negBlock_det_eq_principalMinor (x : Matrix ι ι ℂ) :
    (TauCeti.Fock.negBlock ε x).det = principalMinor x (ε · = -1) := by
  congr 1; ext i j; exact TauCeti.Fock.negBlock_apply (ε := ε) x i j

omit [DecidableEq ι] in
private lemma gaussian_eq_realVac : TauCeti.Fock.gaussian ι = realVac :=
  funext fun x ↦ TauCeti.Fock.gaussian_eq_exp_star_dotProduct x

private lemma heisenbergDatum_apply_eq_beta (x y : ι → ℂ) :
    TauCeti.Fock.heisenbergDatum ε x y = (realHeisenberg ε).β x y := by
  simp only [TauCeti.Fock.heisenbergDatum_apply, TauCeti.Fock.signMatrix_eq_diagonal,
    realHeisenberg, signMatrix]

omit [DecidableEq ι] in
private lemma measure_eq_normalizedVolume : TauCeti.Fock.measure ι = normalizedVolume ι := by
  rw [TauCeti.Fock.measure_def, normalizedVolume, ← Measure.coe_nnreal_smul,
    ← ENNReal.ofReal_coe_nnreal]
  congr 2; simp

private noncomputable def fockEquiv : fockSpace ε ≃ₗᵢ[ℂ] TauCeti.Fock.FockSpace ε where
  toFun v := TauCeti.ReproducingModel.mk v.1 (by rw [measure_eq_normalizedVolume]; exact v.2.1)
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
    refine (integral_congr_ae (g := fun x ↦ ‖v.1 x‖)
      (.of_forall fun x ↦ congrArg norm (TauCeti.ReproducingModel.mk_apply ..))).trans ?_
    rw [measure_eq_normalizedVolume]
    exact (L1.norm_of_fun_eq_integral_norm v.2.1).symm

private lemma fockEquiv_apply (v : fockSpace ε) (x : ι → ℂ) : fockEquiv v x = v x :=
  TauCeti.ReproducingModel.mk_apply ..

private lemma fockEquiv_vacVector :
    fockEquiv (vacVector : fockSpace ε) = TauCeti.ReproducingModel.vacuum :=
  TauCeti.ReproducingModel.ext fun x ↦ by
    rw [fockEquiv_apply, TauCeti.ReproducingModel.vacuum_apply, gaussian_eq_realVac]; rfl

private lemma fockEquiv_polyVector (P : MvPolynomial ι ℂ) :
    fockEquiv (polyVector ε P) = TauCeti.Fock.polyVector ε P :=
  TauCeti.ReproducingModel.ext fun x ↦ by
    have h_coord : holomorphicCoord ε x = TauCeti.Fock.holomorphicCoord ε x := by
      ext i; simp [holomorphicCoord_eq, TauCeti.Fock.holomorphicCoord_apply]
    rw [fockEquiv_apply, polyVector_apply, TauCeti.Fock.polyVector_apply, gaussian_eq_realVac,
      h_coord]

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
    negBlock_det_eq_principalMinor]
  simp_rw [fockEquiv_apply, heisenbergDatum_apply_eq_beta, gaussian_eq_realVac,
    TauCeti.Fock.smul_def]
  rw [measure_eq_normalizedVolume]
  have h_int : Integrable (fun y ↦ v y • heisenbergOp (u • y) (vacElem : fockSpace ε))
      (normalizedVolume ι) :=
    (v.2.1.norm.mul_const ‖(vacElem : fockSpace ε)‖).mono'
      ((Heisenberg.IsVacuum.continuous v).smul
        (heisenbergRep.cont.comp ((continuous_const.smul continuous_id).prodMk
          continuous_const))).aestronglyMeasurable
      (.of_forall fun y ↦ by rw [norm_smul, heisenbergRep.norm_map])
  have h_eq : realWeil u v =
      realMultiplier u • ∫ y, v y • heisenbergOp (u • y) (vacElem : fockSpace ε)
        ∂normalizedVolume ι := by
    simp [realWeil, weilRep, realAction, Heisenberg.Rep.integrated_apply, Heisenberg.Rep.moveBy]
  have h_val := congrArg (valueAt x) h_eq
  rw [valueAt_apply, map_smul, ← ContinuousLinearMap.integral_comp_comm _ h_int] at h_val
  rw [h_val, realMultiplier, smul_eq_mul, toTauCetiU_val]
  congr 1
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [map_smul, valueAt_apply, smul_eq_mul, heisenbergOp_apply]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private lemma raiseOp_eq (i : ι) : raiseOp ε i = TauCeti.Fock.raiseOp ε i := by
  ext P; rcases Int.units_eq_one_or (ε i) with h | h <;> simp [raiseOp, h]

omit [Fintype ι] [DecidableEq ι] in
private lemma lowerOp_eq (i : ι) : lowerOp ε i = TauCeti.Fock.lowerOp ε i := by
  ext P; rcases Int.units_eq_one_or (ε i) with h | h <;> simp [lowerOp, h]

private lemma weilDeriv_eq (Y : Matrix ι ι ℂ) (P : MvPolynomial ι ℂ) :
    weilDeriv ε Y P = TauCeti.oscillatorHom ℂ (fun i ↦ ε i = 1) Y P := by
  simp only [weilDeriv, glOp, LinearMap.sum_apply, LinearMap.smulRight_apply,
    Matrix.entryLinearMap_apply, TauCeti.oscillatorHom_apply,
    ← TauCeti.Fock.raiseOp_eq_oscRaise, ← TauCeti.Fock.lowerOp_eq_oscLower,
    raiseOp_eq, lowerOp_eq]

end FockBridge

/-! ## The inner product of polynomial vectors and their density -/

section FockInnerProduct

open ComplexConjugate Matrix Complex Heisenberg.IsVacuum Finset MvPolynomial

variable {ι : Type _} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

/-- For u in U(ε), the value at 0 of ω₀(u) applied to the vacuum `New.Fock.vacVector` is the inverse
of the principal minor of u on the coordinates of sign −1. -/
@[simp]
lemma realWeil_vacVector_apply_zero (u : USign ε) :
    realWeil u vacVector 0 = (principalMinor u (ε · = -1))⁻¹ := by
  rw [← fockEquiv_apply, fockEquiv_realWeil, fockEquiv_vacVector,
    TauCeti.Fock.weilRep_vacuum_apply_zero, negBlock_det_eq_principalMinor]
  rfl

/-- The matrix coefficient ⟨v_P, ω₀(u)v_Q⟩ of the Weil representation, for u in U(ε) and complex
polynomials P, Q with Fock vectors v_P, v_Q (`New.Fock.polyVector`, applied through the coercion
of polynomials to `New.Fock.fockSpace`). It is conjugate-linear in P. -/
@[simp]
noncomputable abbrev fockMatrixCoeff (u : USign ε) (P Q : MvPolynomial ι ℂ) : ℂ :=
  fockInner P (realWeil u Q)

/-- For u in U(ε) with entries u_ij, an index j and polynomials P, Q, the operator
A_j = `New.Fock.raiseOp` ε j (X_j if ε_j = 1, else −∂_j) on the right of the matrix coefficient
⟨v_Q, ω₀(u) ·⟩ becomes Σ_i u_ij ε_i B_i on the left, where B_i = `New.Fock.lowerOp` ε i
(∂_i if ε_i = 1, else X_i): ⟨v_Q, ω₀(u) v_{A_j P}⟩ = Σ_i u_ij ε_i ⟨v_{B_i Q}, ω₀(u) v_P⟩. -/
lemma fockMatrixCoeff_raiseOp (u : USign ε) (P Q : MvPolynomial ι ℂ) (j : ι) :
    fockMatrixCoeff u Q (raiseOp ε j P) =
      ∑ i : ι, u.val i j * ε i * fockMatrixCoeff u (lowerOp ε i Q) P := by
  simpa only [fockMatrixCoeff, fockInner_eq_innerSL, fockEquiv_realWeil, fockEquiv_polyVector,
    raiseOp_eq, lowerOp_eq, toTauCetiU_val] using
    TauCeti.Fock.innerSL_weilRep_raiseOp (toTauCetiU u) P Q j

/-- For u in U(ε) with entries u_ij, an index j and polynomials P, Q, the operator
B_j = `New.Fock.lowerOp` ε j (∂_j if ε_j = 1, else X_j), times ε_j, on the right of the matrix
coefficient ⟨v_Q, ω₀(u) ·⟩ becomes Σ_i conj(u_ij) A_i on the left, where
A_i = `New.Fock.raiseOp` ε i (X_i if ε_i = 1, else −∂_i):
ε_j ⟨v_Q, ω₀(u) v_{B_j P}⟩ = Σ_i conj(u_ij) ⟨v_{A_i Q}, ω₀(u) v_P⟩. -/
lemma fockMatrixCoeff_lowerOp (u : USign ε) (P Q : MvPolynomial ι ℂ) (j : ι) :
    ε j * fockMatrixCoeff u Q (lowerOp ε j P) =
      ∑ i : ι, conj (u.val i j) * fockMatrixCoeff u (raiseOp ε i Q) P := by
  have h := congrArg ((((ε j : ℤ) : ℂ) * ·))
    (TauCeti.Fock.innerSL_weilRep_lowerOp (toTauCetiU u) P Q j)
  simpa only [fockMatrixCoeff, fockInner_eq_innerSL, fockEquiv_realWeil, fockEquiv_polyVector,
    raiseOp_eq, lowerOp_eq, toTauCetiU_val, ← mul_assoc, TauCeti.Fock.sign_mul_sign, one_mul]
    using h

/-- Multiplication by X_i is adjoint to the derivative ∂_i for the inner product
`New.Fock.fockInner` of polynomial vectors: ⟨v_{X_i P}, v_Q⟩ = ⟨v_P, v_{∂_i Q}⟩. -/
lemma fockInner_X_mul (P Q : MvPolynomial ι ℂ) (i : ι) :
    fockInner (polyVector ε (X i * P)) Q = fockInner (polyVector ε P) (pderiv i Q) := by
  simpa only [fockInner_eq_innerSL, fockEquiv_polyVector] using
    TauCeti.Fock.innerSL_polyVector_X_mul (ε := ε) P Q i

/-- For polynomials P, Q, the inner product ⟨v_P, v_Q⟩ is the Fischer pairing (P̄(∂)Q)(0), where P̄
has the complex conjugate coefficients of P. -/
lemma fockInner_polyVector (P Q : MvPolynomial ι ℂ) :
    fockInner P (polyVector ε Q) = fockPairing ℂ (MvPolynomial.map conj P) Q := by
  rw [fockInner_eq_innerSL, fockEquiv_polyVector, fockEquiv_polyVector,
    TauCeti.Fock.innerSL_polyVector]
  rfl

/-- The Fock vectors v_P of the polynomials P are dense in the Fock space with signs ε. -/
lemma denseRange_polyVector : DenseRange (polyVector ε) := by
  have h : (⇑(polyVector ε) : MvPolynomial ι ℂ → fockSpace ε) =
      fockEquiv.symm ∘ TauCeti.Fock.polyVector ε :=
    funext fun P ↦ by simp [← fockEquiv_polyVector]
  rw [h]
  exact fockEquiv.symm.surjective.denseRange.comp TauCeti.Fock.denseRange_polyVector
    fockEquiv.symm.continuous

end FockInnerProduct

/-!
## The derivative of the real Weil representation on polynomial vectors

`New.Fock.hasDerivAt_realWeil`: along a curve in U(ε) through 1 with velocity Y, ω₀ acts on v_P with
derivative v_Q, where Q = ∑ Y_ab A_a B_b P (`New.Fock.weilDeriv`). The two sides are compared
through their inner products with the dense family of the v_R, using
`New.Fock.fockMatrixCoeff_raiseOp` and `New.Fock.fockMatrixCoeff_lowerOp`.
-/

section FockDerivative

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

/-- If γ is a curve in U(ε) with γ(0) = 1 whose matrix has derivative Y at 0, then
t ↦ `New.Fock.realWeil`(γ(t)) v_P has derivative v_Q at 0 in the Fock space `New.Fock.fockSpace` ε.
Here Q = `New.Fock.weilDeriv` ε Y P = Σ_{a,b} Y_ab A_a B_b P is a polynomial, viewed in the Fock
space as v_Q, and A_a B_b is the ε-dependent quadratic operator in the X_i and ∂_i given by
`New.Fock.glOp` ε a b.

A special case of the standard infinitesimal action of the oscillator representation in the
Bargmann–Fock model by quadratic operators in X_i and ∂_i. -/
theorem hasDerivAt_realWeil {γ : ℝ → USign ε} {Y : Matrix ι ι ℂ} (hγ_zero : γ 0 = 1)
    (hγ : HasDerivAt (fun t : ℝ ↦ ((γ t : GL ι ℂ) : Matrix ι ι ℂ)) Y 0) (P : MvPolynomial ι ℂ) :
    HasDerivAt (fun t : ℝ ↦ realWeil (γ t) (polyVector ε P)) (weilDeriv ε Y P) 0 := by
  have h := (fockEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars
    ℝ).hasFDerivAt.comp_hasDerivAt 0
    (TauCeti.Fock.hasDerivAt_weilRep_polyVector_of_eq_one (γ := fun t ↦ toTauCetiU (γ t))
      (by simp [hγ_zero]) hγ P)
  simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ← fockEquiv_polyVector, ← fockEquiv_realWeil,
    LinearIsometryEquiv.symm_apply_apply, weilDeriv_eq] using h

end FockDerivative

end New.Fock
