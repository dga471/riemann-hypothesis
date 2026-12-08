module

import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Gram.Polar
import TauCeti.MeasureTheory.Measure.Haar.Matrix.Complex
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Topology.Instances.Matrix
public import Lib.DiscreteSeries.Haar.GramCoordinates
public import Lib.DiscreteSeries.Haar.CayleyChart

/-!
# The polar formula for the Gram map on bases

Let `J` be a hermitian involution of size `r` and `G = U(J)`, with the compact dual Haar measure
`dγ` (`New.haarU`). A basis `Y` whose Gram matrix `T = Yᴴ J Y` is near `J` is `γ σ(T)`, with `γ` in
`G` and `σ` a local section of the Gram map (`New.exists_isGramSection`).

* `New.IsGramSection.lintegral_eq`: the polar formula `dY = (vol U(r) / 2 ^ r) dγ dT`, where
  `vol U(r)` is `New.volU r`. The Jacobian is computed on tangent vectors: `Yᴴ J dY` has hermitian
  part `dT / 2`, and for fixed `T` it is `σᴴ (J γ⁻¹ dγ) σ`, which is skew-hermitian. The constant
  does not depend on the signature of `J`.

Notions from other files:
* `IsHermitianInvolution J`: the complex matrix `J` is hermitian and `J * J = 1`;
* `U J`: the group of `g` with `gᴴ * J * g = J`, where `volume` is the Haar measure `New.haarU J`,
  normalized so that it has mass `1` for `J = 1`;
* `gramCoords J Y`: the real coordinates of the hermitian matrix `Yᴴ * J * Y`;
* `cayleyChart J`: the Cayley parametrization of almost all of `U J` by real matrices `y` with
  `(cayleyDenom J y).det ≠ 0`; the density of the Haar measure there is `cayleyDensity J y` divided
  by `volU r`;
* `logDerivU (cayleyChart J) y`: the linear map `v ↦ γᴴ J dγ(v)`, with `γ = cayleyChart J y`;
* `skewAddHerm`: the linear equivalence from pairs of real matrices to complex matrices; its inverse
  sends `X` to the coordinates of the hermitian matrix `X + Xᴴ` and of the skew-hermitian matrix
  `(X - Xᴴ) / 2`.

## Relation to the literature

Known result: the invariant measure `dY / dT` on tuples of vectors with a given Gram matrix. Source:
C. L. Siegel, Über die analytische Theorie der quadratischen Formen, Ann. of Math. 36 (1935).
-/

@[expose] public section

noncomputable section

namespace New

open Matrix MeasureTheory Measure Complex Fintype ENNReal Norms.L2Operator Filter Topology

variable {ι n : Type} [Fintype ι] [DecidableEq ι] [DecidableEq n] {J : Matrix ι ι ℂ}

theorem gramCoords_U_mul (g : U J) (Y : Matrix ι n ℂ) :
    gramCoords J ((g : Matrix ι ι ℂ) * Y) = gramCoords J Y := by
  rw [gramCoords, U.gram_invariant, gramCoords]

section

variable [Fintype n] [IsHermitianInvolution J]

/-- The Haar measure of `U J` is invariant under right translations. -/
instance : (volume (α := U J)).IsMulRightInvariant :=
  ⟨fun g ↦ (measurePreserving_haarU 1 g 1 (.mulRight g)
    (by simpa [star_eq_conjTranspose] using mem_unitaryGroupOf_iff.1 g.property) (by simp)).map_eq⟩

theorem IsHermitianInvolution.norm_det : ‖J.det‖ = 1 :=
  CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary IsHermitianInvolution.mem_unitary)

omit [DecidableEq n] in
/-- Left multiplication by an element of the unitary group `U J` preserves Lebesgue measure on
tuples of vectors. -/
theorem measurePreserving_U_mul (g : U J) :
    MeasurePreserving fun y : Matrix ι n ℂ ↦ (g : Matrix ι ι ℂ) * y :=
  measurePreserving_mul_left_of_norm_det_eq_one (U.norm_det g)

variable (J) in
/-- The map `σ` is a differentiable section of the Gram map over the open set `V` of real
coordinates `t` of hermitian matrices, and its values there are bases. -/
structure IsGramSection (V : Set (Matrix ι ι ℝ)) (σ : Matrix ι ι ℝ → Matrix ι ι ℂ) : Prop where
  /-- The set `V` is open. -/
  isOpen : IsOpen V
  /-- The map `σ` is measurable on the whole space. -/
  measurable : Measurable σ
  /-- The map `σ` is differentiable on `V`. -/
  differentiableAt {t : Matrix ι ι ℝ} : t ∈ V → DifferentiableAt ℝ σ t
  /-- For `t` in `V` the Gram matrix of `σ t` has the coordinates `t`. -/
  gramCoords_eq {t : Matrix ι ι ℝ} : t ∈ V → gramCoords J (σ t) = t
  /-- For `t` in `V` the matrix `σ t` is invertible. -/
  isUnit {t : Matrix ι ι ℝ} : t ∈ V → IsUnit (σ t)

variable (J) in
/-- There are an open set `V` of coordinates of Gram matrices, containing those of `1ᴴ * J * 1 = J`,
and a differentiable section of the Gram map over `V` through the standard basis `1`. -/
theorem exists_isGramSection :
    ∃ (V : Set (Matrix ι ι ℝ)) (σ : Matrix ι ι ℝ → Matrix ι ι ℂ),
      IsGramSection J V σ ∧
      gramCoords J (1 : Matrix ι ι ℂ) ∈ V ∧
      σ (gramCoords J (1 : Matrix ι ι ℂ)) = 1 := by
  obtain ⟨V, σ, hσ, hbase, hσ_base⟩ :=
    Matrix.exists_isGramSection (A := J) IsHermitianInvolution.isHermitian
      IsHermitianInvolution.isUnit
  -- Pull the section on Hermitian matrices back to their real coordinates.
  let H : Matrix ι ι ℝ →ₗ[ℝ] selfAdjoint.submodule ℝ (Matrix ι ι ℂ) :=
    (-I • skewOfReal).codRestrict _ fun t ↦ conjTranspose_hermOfReal t
  have hH (t : Matrix ι ι ℝ) : (H t : Matrix ι ι ℂ) = hermOfReal t := rfl
  have hJ : H (gramCoords J 1) = ⟨J, IsHermitianInvolution.isHermitian.isSelfAdjoint⟩ := by
    apply Subtype.ext
    rw [hH, hermOfReal_gramCoords IsHermitianInvolution.isHermitian]
    simp
  refine ⟨H ⁻¹' V, σ ∘ H, ?_, by simpa only [Set.mem_preimage, hJ] using hbase, ?_⟩
  · refine ⟨hσ.isOpen.preimage H.continuous_of_finiteDimensional,
      hσ.measurable.comp H.continuous_of_finiteDimensional.measurable, fun ht ↦ ?_, fun ht ↦ ?_,
      fun ht ↦ hσ.isUnit ht⟩
    · exact (hσ.differentiableAt ht).comp _ H.toContinuousLinearMap.differentiableAt
    · simpa only [Function.comp_apply, gramCoords, hσ.conjTranspose_mul_mul ht, hH] using
        skewCoords_I_smul_hermOfReal _
  · simpa only [Function.comp_apply, hJ] using hσ_base

end

namespace IsGramSection

variable {V S : Set (Matrix ι ι ℝ)} {σ : Matrix ι ι ℝ → Matrix ι ι ℂ}

/-- A section of the Gram map over `V` restricts to a section over each open subset of `V`. -/
theorem mono (hσ : IsGramSection J V σ) (hS : IsOpen S) (hSV : S ⊆ V) : IsGramSection J S σ :=
  ⟨hS, hσ.measurable, fun ht ↦ hσ.differentiableAt (hSV ht), fun ht ↦ hσ.gramCoords_eq (hSV ht),
    fun ht ↦ hσ.isUnit (hSV ht)⟩

variable [IsHermitianInvolution J]

variable (hσ : IsGramSection J V σ)
include hσ

/-- Let `J` be a hermitian involution, and let `σ` be a differentiable section over the open set `V`
of the Gram map `gramCoords J` (the real coordinates of `Yᴴ J Y`), whose values `σ t` are
invertible. Then every complex matrix `Y` with `t = gramCoords J Y` in `V` is `γ σ(t)` for some `γ`
in `U(J)`. -/
theorem exists_mul_eq {Y : Matrix ι ι ℂ} (hY : gramCoords J Y ∈ V) :
    ∃ γ : U J, (γ : Matrix ι ι ℂ) * σ (gramCoords J Y) = Y := by
  set Z : Matrix ι ι ℂ := σ (gramCoords J Y)
  have h_unit : IsUnit Z.det := (isUnit_iff_isUnit_det Z).1 (hσ.isUnit hY)
  have h_gram : Yᴴ * J * Y = Zᴴ * J * Z := by
    simp only [← hermOfReal_gramCoords IsHermitianInvolution.isHermitian, Z, hσ.gramCoords_eq hY]
  have h_mem : (Y * Z⁻¹)ᴴ * J * (Y * Z⁻¹) = J :=
    conjTranspose_mul_inv_mul_mul_mul_inv h_unit h_gram.symm
  exact ⟨U.of IsHermitianInvolution.isUnit _ h_mem, nonsing_inv_mul_cancel_right Z Y h_unit⟩

end IsGramSection

/-! ### Private bridge to TauCeti's Hermitian/skew-Hermitian Lebesgue and Cayley measures -/

section TauCetiBridge

private def hermEquiv (e : ι ≃ Fin (card ι)) :
    Matrix ι ι ℝ ≃ₗ[ℝ] selfAdjoint.submodule ℝ (Matrix (Fin (card ι)) (Fin (card ι)) ℂ) where
  toFun t := ⟨(hermOfReal t).reindex e e, by
    change star ((hermOfReal t).reindex e e) = (hermOfReal t).reindex e e
    rw [star_eq_conjTranspose, conjTranspose_reindex, conjTranspose_hermOfReal]⟩
  invFun H := skewCoords (I • (H : Matrix (Fin (card ι)) (Fin (card ι)) ℂ).reindex e.symm e.symm)
  map_add' t₁ t₂ := Subtype.ext (by simp [hermOfReal, reindex_apply, submatrix_add])
  map_smul' c t := Subtype.ext (by ext i j; simp [hermOfReal, reindex_apply]; ring)
  left_inv t := by simp [reindex_apply, submatrix_submatrix]
  right_inv H := Subtype.ext <| by
    have hH : ((H : Matrix _ _ ℂ).reindex e.symm e.symm).IsHermitian := by
      rw [IsHermitian, conjTranspose_reindex, ← star_eq_conjTranspose, selfAdjoint.mem_iff.1 H.property]
    have hskew : (I • (H : Matrix _ _ ℂ).reindex e.symm e.symm)ᴴ =
        -(I • (H : Matrix _ _ ℂ).reindex e.symm e.symm) := by
      simp [conjTranspose_smul]
    simp [hermOfReal, smul_smul, reindex_apply, submatrix_submatrix]

private theorem measurePreserving_hermEquiv (e : ι ≃ Fin (card ι)) :
    MeasurePreserving (hermEquiv e) volume (TauCeti.hermitianLebesgue (card ι)) := by
  let φ : Matrix ι ι ℝ ≃ₗ[ℝ] (Fin (card ι) × Fin (card ι) → ℝ) :=
    (hermEquiv e).trans (TauCeti.hermitianCoordinates (card ι)).toLinearEquiv
  have hφ_norm (t : Matrix ι ι ℝ) :
      ∑ p : Fin (card ι) × Fin (card ι), (φ t p) ^ 2 = ∑ a, ∑ b, (t a b) ^ 2 := by
    have h_pair (i j : Fin (card ι)) :
        (φ t (i, j)) ^ 2 + (φ t (j, i)) ^ 2 =
          (t (e.symm i) (e.symm j)) ^ 2 + (t (e.symm j) (e.symm i)) ^ 2 := by
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hne : e.symm i ≠ e.symm j := fun h ↦ hij.ne (e.symm.injective h)
        have h1 : φ t (i, j) = (t (e.symm i) (e.symm j) + t (e.symm j) (e.symm i)) / √2 := by
          change TauCeti.hermitianCoordinates (card ι) (hermEquiv e t) (i, j) = _
          rw [TauCeti.hermitianCoordinates_apply_of_le _ _ hij.le]
          simp [hermEquiv, hermOfReal, skewOfReal, hne, Complex.div_ofReal_re]
        have h2 : φ t (j, i) = (t (e.symm j) (e.symm i) - t (e.symm i) (e.symm j)) / √2 := by
          change TauCeti.hermitianCoordinates (card ι) (hermEquiv e t) (j, i) = _
          rw [TauCeti.hermitianCoordinates_apply_of_gt _ _ hij]
          simp [hermEquiv, hermOfReal, skewOfReal, hne, Complex.div_ofReal_im]
          ring
        rw [h1, h2, div_pow, div_pow, Real.sq_sqrt zero_le_two]
        ring
      · have h1 : φ t (i, i) = t (e.symm i) (e.symm i) := by
          change TauCeti.hermitianCoordinates (card ι) (hermEquiv e t) (i, i) = _
          rw [TauCeti.hermitianCoordinates_apply_of_le _ _ le_rfl]
          simp [hermEquiv, hermOfReal, skewOfReal]
        rw [h1]
      · have hne : e.symm j ≠ e.symm i := fun h ↦ hji.ne (e.symm.injective h)
        have h1 : φ t (i, j) = (t (e.symm i) (e.symm j) - t (e.symm j) (e.symm i)) / √2 := by
          change TauCeti.hermitianCoordinates (card ι) (hermEquiv e t) (i, j) = _
          rw [TauCeti.hermitianCoordinates_apply_of_gt _ _ hji]
          simp [hermEquiv, hermOfReal, skewOfReal, hne, Complex.div_ofReal_im]
          ring
        have h2 : φ t (j, i) = (t (e.symm j) (e.symm i) + t (e.symm i) (e.symm j)) / √2 := by
          change TauCeti.hermitianCoordinates (card ι) (hermEquiv e t) (j, i) = _
          rw [TauCeti.hermitianCoordinates_apply_of_le _ _ hji.le]
          simp [hermEquiv, hermOfReal, skewOfReal, hne, Complex.div_ofReal_re]
        rw [h1, h2, div_pow, div_pow, Real.sq_sqrt zero_le_two]
        ring
    have h_sum : ∑ i, ∑ j, ((φ t (i, j)) ^ 2 + (φ t (j, i)) ^ 2) =
        ∑ i, ∑ j, ((t (e.symm i) (e.symm j)) ^ 2 + (t (e.symm j) (e.symm i)) ^ 2) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ h_pair i j
    simp only [Finset.sum_add_distrib] at h_sum
    have hL : ∑ i, ∑ j, (φ t (j, i)) ^ 2 = ∑ i, ∑ j, (φ t (i, j)) ^ 2 := Finset.sum_comm
    have hR : ∑ i, ∑ j, (t (e.symm j) (e.symm i)) ^ 2 = ∑ i, ∑ j, (t (e.symm i) (e.symm j)) ^ 2 :=
      Finset.sum_comm
    rw [hL, hR] at h_sum
    have h_eq : ∑ i, ∑ j, (φ t (i, j)) ^ 2 = ∑ i, ∑ j, (t (e.symm i) (e.symm j)) ^ 2 := by linarith
    rw [Fintype.sum_prod_type, h_eq, e.symm.sum_comp (fun a ↦ ∑ j, t a (e.symm j) ^ 2)]
    exact Finset.sum_congr rfl fun a _ ↦ e.symm.sum_comp (fun b ↦ t a b ^ 2)
  have hφ_mp : MeasurePreserving φ volume volume :=
    HasGaussianIntegral.measurePreserving φ hφ_norm
  have h_comp : ⇑(hermEquiv e) = ⇑(TauCeti.hermitianCoordinates (card ι)).symm ∘ ⇑φ := by
    funext t
    simp [φ]
  rw [h_comp]
  exact (TauCeti.measurePreserving_hermitianCoordinates_symm (card ι)).comp hφ_mp

private def skewEquiv (e : ι ≃ Fin (card ι)) :
    Matrix ι ι ℝ ≃ₗ[ℝ] skewAdjoint.submodule ℝ (Matrix (Fin (card ι)) (Fin (card ι)) ℂ) :=
  (hermEquiv e).trans
    (TauCeti.skewAdjointEquivSelfAdjoint (-Units.mk0 I I_ne_zero)
      (neg_mem Complex.val_mk0_I_mem_skewAdjoint)).symm

private theorem coe_skewEquiv (e : ι ≃ Fin (card ι)) (y : Matrix ι ι ℝ) :
    (skewEquiv e y : Matrix (Fin (card ι)) (Fin (card ι)) ℂ) = (skewOfReal y).reindex e e := by
  ext i j
  simp [skewEquiv, hermEquiv, hermOfReal, reindex_apply, ← mul_assoc]

private theorem measurePreserving_skewEquiv (e : ι ≃ Fin (card ι)) :
    MeasurePreserving (skewEquiv e) volume (TauCeti.skewHermitianLebesgue (card ι)) := by
  have h_map : MeasurePreserving
      (TauCeti.skewAdjointEquivSelfAdjoint (-Units.mk0 I I_ne_zero)
        (neg_mem Complex.val_mk0_I_mem_skewAdjoint)).symm
      (TauCeti.hermitianLebesgue (card ι)) (TauCeti.skewHermitianLebesgue (card ι)) :=
    ⟨(TauCeti.skewAdjointEquivSelfAdjoint (-Units.mk0 I I_ne_zero)
      (neg_mem Complex.val_mk0_I_mem_skewAdjoint)).symm.continuous_of_finiteDimensional.measurable,
      (TauCeti.skewHermitianLebesgue_def (card ι)).symm⟩
  exact h_map.comp (measurePreserving_hermEquiv e)

private def reindexU (e : ι ≃ Fin (card ι)) (J : Matrix ι ι ℂ) :
    U J → Matrix.unitaryGroupOf (J.reindex e e) := fun g ↦
  ⟨Units.map (Matrix.reindexAlgEquiv ℂ ℂ e).toMonoidHom g.1, by
    rw [Matrix.mem_unitaryGroupOf_iff]
    change star ((g : Matrix ι ι ℂ).reindex e e) * J.reindex e e * (g : Matrix ι ι ℂ).reindex e e =
      J.reindex e e
    rw [star_eq_conjTranspose, conjTranspose_reindex]
    have h_alg : ∀ A B : Matrix ι ι ℂ, A.reindex e e * B.reindex e e = (A * B).reindex e e :=
      fun A B ↦ (map_mul (Matrix.reindexAlgEquiv ℂ ℂ e) A B).symm
    rw [h_alg, h_alg]
    exact congrArg (reindex e e) (by simpa [star_eq_conjTranspose] using
      Matrix.mem_unitaryGroupOf_iff.1 g.property)⟩

private theorem coe_reindexU (e : ι ≃ Fin (card ι)) (J : Matrix ι ι ℂ) (g : U J) :
    ((reindexU e J g : GL (Fin (card ι)) ℂ) : Matrix (Fin (card ι)) (Fin (card ι)) ℂ) =
      (g : Matrix ι ι ℂ).reindex e e := rfl

private theorem lintegral_reindexU [IsHermitianInvolution J] (e : ι ≃ Fin (card ι))
    {F : Matrix.unitaryGroupOf (J.reindex e e) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g : U J, F (reindexU e J g) =
      (ENNReal.ofReal (volU (card ι)))⁻¹ *
        ∫⁻ γ, F γ ∂Matrix.unitaryGroupOf.cayleyMeasure (J.reindex e e)
          (TauCeti.skewHermitianLebesgue (card ι)) := by
  let reAlg := Matrix.reindexAlgEquiv ℂ ℂ e
  have h_re_mul (A B : Matrix ι ι ℂ) : A.reindex e e * B.reindex e e = (A * B).reindex e e :=
    (map_mul reAlg A B).symm
  have h_re_one : (1 : Matrix ι ι ℂ).reindex e e = 1 := map_one reAlg
  let J' : Matrix (Fin (card ι)) (Fin (card ι)) ℂ := J.reindex e e
  have hJ'_herm : J'.IsHermitian := by
    rw [IsHermitian, conjTranspose_reindex, IsHermitianInvolution.isHermitian.eq]
  have hJ'_mul : J' * J' = 1 := by
    rw [h_re_mul, IsHermitianInvolution.mul_self, h_re_one]
  have hJ'_inv : J'⁻¹ = J⁻¹.reindex e e := by
    have h1 : J'⁻¹ = J' := inv_eq_left_inv hJ'_mul
    have h2 : J⁻¹ = J := inv_eq_left_inv IsHermitianInvolution.mul_self
    rw [h1, h2]
  have h_denom (y : Matrix ι ι ℝ) :
      1 - (2 : ℂ)⁻¹ • (J'⁻¹ * (skewEquiv e y : Matrix (Fin (card ι)) (Fin (card ι)) ℂ)) =
        (cayleyDenom J y).reindex e e := by
    rw [hJ'_inv, coe_skewEquiv, h_re_mul]
    simp [cayleyDenom, reindex_apply, submatrix_sub, submatrix_smul]
  have h_src (y : Matrix ι ι ℝ) :
      skewEquiv e y ∈ Matrix.unitaryGroupOf.cayleyChartSource J' ↔ (cayleyDenom J y).det ≠ 0 := by
    rw [Matrix.unitaryGroupOf.mem_cayleyChartSource_iff_det_ne_zero, h_denom, det_reindex_self]
  have h_chart (y : Matrix ι ι ℝ) (hy : (cayleyDenom J y).det ≠ 0) :
      Matrix.unitaryGroupOf.cayleyChartUnitary J' (skewEquiv e y) = reindexU e J (cayleyChart J y) := by
    apply Subtype.ext
    apply Units.ext
    rw [Matrix.unitaryGroupOf.coe_cayleyChartUnitary hJ'_herm ((h_src y).2 hy),
      Matrix.unitaryGroupOf.cayleyChart_eq, h_denom, coe_reindexU, val_cayleyChart_coe]
    have h_inv : ((cayleyDenom J y).reindex e e)⁻¹ = (cayleyDenom J y)⁻¹.reindex e e := by
      have hu : IsUnit (cayleyDenom J y).det := isUnit_iff_ne_zero.2 hy
      refine inv_eq_right_inv ?_
      rw [h_re_mul, mul_nonsing_inv _ hu, h_re_one]
    have h_lhs : 1 + (2 : ℂ)⁻¹ • (J'⁻¹ * (skewEquiv e y : Matrix _ _ ℂ)) =
        ((2 : ℂ) • (1 : Matrix ι ι ℂ) - cayleyDenom J y).reindex e e := by
      rw [hJ'_inv, coe_skewEquiv, h_re_mul]
      simp [cayleyDenom, reindex_apply, submatrix_add, submatrix_smul, two_smul]
    rw [h_inv, h_lhs, h_re_mul, sub_mul, smul_mul, one_mul,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hy)]
    simp [cayleyDenom, reindex_apply, submatrix_sub, submatrix_smul]
  have h_dens (y : Matrix ι ι ℝ) :
      Matrix.unitaryGroupOf.cayleyDensity J' (skewEquiv e y) =
        ENNReal.ofReal (cayleyDensity J y) := by
    rw [Matrix.unitaryGroupOf.cayleyDensity_def, h_denom, det_reindex_self, card_fin,
      Complex.normSq_eq_norm_sq, cayleyDensity, IsHermitianInvolution.norm_det (J := J), one_mul]
  rw [Matrix.unitaryGroupOf.lintegral_cayleyMeasure _ hJ'_herm hF,
    ← (measurePreserving_skewEquiv e).lintegral_comp
      (f := fun S ↦ Matrix.unitaryGroupOf.cayleyDensity J' S *
        F (Matrix.unitaryGroupOf.cayleyChartUnitary J' S))
      (Matrix.unitaryGroupOf.measurable_cayleyDensity.mul
        (hF.comp (Matrix.unitaryGroupOf.measurable_cayleyChartUnitary hJ'_herm))),
    lintegral_eq_cayleyChart (fun g ↦ F (reindexU e J g)),
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (volU_pos _)).ne'),
    ← lintegral_indicator measurableSet_det_cayleyDenom_ne_zero]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : (cayleyDenom J y).det ≠ 0
  · simp only [Set.indicator_of_mem (show y ∈ {y | (cayleyDenom J y).det ≠ 0} from hy),
      h_chart y hy, h_dens y, ← mul_assoc, ENNReal.ofReal_div_of_pos (volU_pos _),
      ENNReal.div_eq_inv_mul]
  · rw [Set.indicator_of_notMem (show y ∉ {y | (cayleyDenom J y).det ≠ 0} from hy),
      Matrix.unitaryGroupOf.cayleyDensity_of_notMem (mt (h_src y).1 hy), zero_mul, mul_zero]

end TauCetiBridge

namespace IsGramSection

variable {V : Set (Matrix ι ι ℝ)} {σ : Matrix ι ι ℝ → Matrix ι ι ℂ} [IsHermitianInvolution J]
  (hσ : IsGramSection J V σ)
include hσ

/-- The polar formula. Let `J` be a hermitian involution, let `σ` be a differentiable section with
invertible values over the open set `V` of the Gram map `gramCoords J` (the real coordinates, in the
sense of `hermOfReal`, of `Yᴴ J Y`), and let `K ≥ 0` be measurable. On the matrices `Y = γ σ(t)`
with `γ` in `U(J)` and `t = gramCoords J Y` in `V`, Lebesgue measure is
`dY = (vol U(r) / 2 ^ r) dγ dt`, where `r` is the size of the matrices, `vol U(r) = New.volU r` and
`dγ` is the compact dual Haar measure `New.haarU J`, the `volume` of `U J`; that is,
`∫ Y in gramCoords J ⁻¹' V, K Y` equals that constant times `∫ t in V, ∫ γ, K (γ σ(t))`. -/
theorem lintegral_eq {K : Matrix ι ι ℂ → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ Y : Matrix ι ι ℂ in gramCoords J ⁻¹' V, K Y =
      ENNReal.ofReal (volU (card ι) / 2 ^ card ι) *
        ∫⁻ t : Matrix ι ι ℝ in V, ∫⁻ g : U J, K ((g : Matrix ι ι ℂ) * σ t) := by
  let e : ι ≃ Fin (card ι) := Fintype.equivFin ι
  let reAlg := Matrix.reindexAlgEquiv ℂ ℂ e
  have h_re_mul (A B : Matrix ι ι ℂ) : A.reindex e e * B.reindex e e = (A * B).reindex e e :=
    (map_mul reAlg A B).symm
  have h_re_one : (1 : Matrix ι ι ℂ).reindex e e = 1 := map_one reAlg
  let J' : Matrix (Fin (card ι)) (Fin (card ι)) ℂ := J.reindex e e
  have hJ'_herm : J'.IsHermitian := by
    rw [IsHermitian, conjTranspose_reindex, IsHermitianInvolution.isHermitian.eq]
  have hJ'_mul : J' * J' = 1 := by
    rw [h_re_mul, IsHermitianInvolution.mul_self, h_re_one]
  let V' : Set (selfAdjoint.submodule ℝ (Matrix (Fin (card ι)) (Fin (card ι)) ℂ)) :=
    (hermEquiv e).symm ⁻¹' V
  let σ' : selfAdjoint.submodule ℝ (Matrix (Fin (card ι)) (Fin (card ι)) ℂ) →
      Matrix (Fin (card ι)) (Fin (card ι)) ℂ :=
    fun T ↦ (σ ((hermEquiv e).symm T)).reindex e e
  have hσ' : Matrix.IsGramSection J' V' σ' := by
    have h_symm_cont : Continuous (hermEquiv e).symm :=
      (hermEquiv e).symm.continuous_of_finiteDimensional
    have h_re_cont : Continuous fun M : Matrix ι ι ℂ ↦ M.reindex e e :=
      (Matrix.reindexLinearEquiv ℝ ℂ e e).continuous_of_finiteDimensional
    refine ⟨hσ.isOpen.preimage h_symm_cont,
      h_re_cont.measurable.comp (hσ.measurable.comp h_symm_cont.measurable),
      fun {T} hT ↦ ?_, fun {T} hT ↦ ?_, fun {T} hT ↦ ?_⟩
    · have h1 : DifferentiableAt ℝ σ ((hermEquiv e).symm T) := hσ.differentiableAt hT
      let idL : Matrix ι ι ℂ →L[ℝ] Matrix (Fin (card ι)) (Fin (card ι)) ℂ :=
        (Matrix.reindexLinearEquiv ℝ ℂ e e).toContinuousLinearMap
      exact idL.differentiableAt.comp T
        (h1.comp T (hermEquiv e).symm.toContinuousLinearMap.differentiableAt)
    · change ((σ ((hermEquiv e).symm T)).reindex e e)ᴴ * J' *
        (σ ((hermEquiv e).symm T)).reindex e e = T
      rw [conjTranspose_reindex, h_re_mul, h_re_mul,
        ← hermOfReal_gramCoords IsHermitianInvolution.isHermitian, hσ.gramCoords_eq hT]
      exact congrArg Subtype.val ((hermEquiv e).apply_symm_apply T)
    · exact (hσ.isUnit hT).map reAlg.toMonoidHom
  let K' : Matrix (Fin (card ι)) (Fin (card ι)) ℂ → ℝ≥0∞ := fun Y' ↦ K (Y'.reindex e.symm e.symm)
  have hK' : Measurable K' :=
    hK.comp (Matrix.reindexLinearEquiv ℂ ℂ e.symm e.symm).continuous_of_finiteDimensional.measurable
  have h_polar := hσ'.lintegral_eq_of_mul_self_eq_one hJ'_herm hJ'_mul hK'
  have h_re_mp : MeasurePreserving (Matrix.reindexLinearEquiv ℝ ℂ e e) volume volume := by
    refine HasGaussianIntegral.measurePreserving _ fun Y ↦ ?_
    change ∑ i, ∑ j, ‖Y (e.symm i) (e.symm j)‖ ^ 2 = ∑ a, ∑ b, ‖Y a b‖ ^ 2
    rw [e.symm.sum_comp (fun a ↦ ∑ j, ‖Y a (e.symm j)‖ ^ 2)]
    exact Finset.sum_congr rfl fun a _ ↦ e.symm.sum_comp (fun b ↦ ‖Y a b‖ ^ 2)
  have h_pre : (Matrix.reindexLinearEquiv ℝ ℂ e e) ⁻¹'
      ((fun Y' : Matrix (Fin (card ι)) (Fin (card ι)) ℂ ↦ Y'ᴴ * J' * Y') ⁻¹' ((↑) '' V')) =
      gramCoords J ⁻¹' V := by
    ext Y
    simp only [Set.mem_preimage, Set.mem_image, Matrix.coe_reindexLinearEquiv]
    constructor
    · rintro ⟨T, hT, h_eq⟩
      have h_eq' : hermEquiv e (gramCoords J Y) = T := by
        apply Subtype.ext
        rw [h_eq, conjTranspose_reindex, h_re_mul, h_re_mul]
        simp [hermEquiv, hermOfReal_gramCoords IsHermitianInvolution.isHermitian]
      simpa [V', ← h_eq'] using hT
    · intro hY
      refine ⟨hermEquiv e (gramCoords J Y), by simpa [V'] using hY, ?_⟩
      rw [conjTranspose_reindex, h_re_mul, h_re_mul]
      simp [hermEquiv, hermOfReal_gramCoords IsHermitianInvolution.isHermitian]
  have h_lhs : ∫⁻ Y : Matrix ι ι ℂ in gramCoords J ⁻¹' V, K Y =
      ∫⁻ Y' in (fun Y' : Matrix (Fin (card ι)) (Fin (card ι)) ℂ ↦ Y'ᴴ * J' * Y') ⁻¹' ((↑) '' V'),
        K' Y' := by
    rw [← h_pre]
    have h_emb :=
      (Matrix.reindexLinearEquiv ℝ ℂ e e).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    simpa [K', Matrix.coe_reindexLinearEquiv, reindex_apply, submatrix_submatrix] using
      h_re_mp.setLIntegral_comp_preimage_emb h_emb K' _
  have h_inner (t : Matrix ι ι ℝ) :
      ∫⁻ γ, K' (((γ : GL (Fin (card ι)) ℂ) : Matrix (Fin (card ι)) (Fin (card ι)) ℂ) *
            σ' (hermEquiv e t))
          ∂Matrix.unitaryGroupOf.cayleyMeasure J' (TauCeti.skewHermitianLebesgue (card ι)) =
        ENNReal.ofReal (volU (card ι)) * ∫⁻ g : U J, K ((g : Matrix ι ι ℂ) * σ t) := by
    have hF : Measurable fun γ : Matrix.unitaryGroupOf J' ↦
        K' (((γ : GL (Fin (card ι)) ℂ) : Matrix _ _ ℂ) * σ' (hermEquiv e t)) :=
      hK'.comp ((Matrix.unitaryGroupOf.continuous_val.measurable).mul measurable_const)
    have h_eq := lintegral_reindexU (J := J) e hF
    have h_simp : ∀ g : U J,
        K' (((reindexU e J g : GL (Fin (card ι)) ℂ) : Matrix _ _ ℂ) * σ' (hermEquiv e t)) =
          K ((g : Matrix ι ι ℂ) * σ t) := fun g ↦ by
      simp [K', σ', coe_reindexU, reindex_apply, submatrix_submatrix]
    simp only [h_simp] at h_eq
    rw [h_eq, ← mul_assoc,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 (volU_pos _)).ne' ENNReal.ofReal_ne_top, one_mul]
  have h_rhs :
      ∫⁻ T in V', ∫⁻ γ, K' (((γ : GL (Fin (card ι)) ℂ) : Matrix _ _ ℂ) * σ' T)
          ∂Matrix.unitaryGroupOf.cayleyMeasure J' (TauCeti.skewHermitianLebesgue (card ι))
          ∂TauCeti.hermitianLebesgue (card ι) =
        ENNReal.ofReal (volU (card ι)) *
          ∫⁻ t : Matrix ι ι ℝ in V, ∫⁻ g : U J, K ((g : Matrix ι ι ℂ) * σ t) := by
    have h_emb := (hermEquiv e).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    have h_preV : hermEquiv e ⁻¹' V' = V := by ext t; simp [V']
    rw [← (measurePreserving_hermEquiv e).setLIntegral_comp_preimage_emb h_emb _ V', h_preV,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_congr_fun hσ.isOpen.measurableSet fun t _ ↦ h_inner t
  rw [h_lhs, h_polar, h_rhs, ← mul_assoc, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul]

end IsGramSection

end New

end
