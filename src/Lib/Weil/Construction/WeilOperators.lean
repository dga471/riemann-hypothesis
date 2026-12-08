module

public import Lib.Weil.Construction.HeisenbergModel
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.RingHomIsometric
import TauCeti.Analysis.HeisenbergModel.WeilOperators
import TauCeti.Analysis.HeisenbergModel.Wiener
import TauCeti.Analysis.HeisenbergModel.OrthogonalSum
import TauCeti.Analysis.HeisenbergModel.Transport

/-!
# Weil operators, orthogonal sums and transport of the reproducing model

This file defines the Weil operators of a multiplier action of a group `G` on `W` on the
reproducing model of a vacuum. It proves their cocycle relation, and shows that they preserve the
inner product. For cocycle `1` it defines the Weil representation and proves that it intertwines
the Heisenberg operators and is continuous. The file then treats orthogonal sums `W = W₁ × W₂`,
with tensor products of model vectors and Wiener's bound, and the transport of the model along
isomorphisms.

## Main definitions and results

* `New.Heisenberg.IsVacuum.weilOp_inv_mul_weilOp_mul_weilOp`,
  `New.Heisenberg.IsVacuum.modelInner_weilOp`: the Weil operators `New.Heisenberg.IsVacuum.weilOp`
  satisfy the cocycle relation and preserve the inner product.
* `New.Heisenberg.IsVacuum.weilRep`: for c = 1 the Weil representation; it intertwines ρ(x) and
  ρ(gx) (`New.Heisenberg.IsVacuum.weilRep_heisenbergOp`) and, for first countable G, is jointly
  continuous (`New.Heisenberg.IsVacuum.continuous_weilRep`). Elements that preserve `e` act by Δ(g)
  times substitution (`New.Heisenberg.IsVacuum.weilRep_apply_of_vacuum_smul`). The operator of g
  has norm at most ‖vac‖ |Δ(g)| (`New.Heisenberg.IsVacuum.norm_weilRep_le`).
-/

@[expose] public section

noncomputable section

/-!
## Private TauCeti bridges
-/

namespace New.Heisenberg

open MeasureTheory

section Bridges

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W]

private def toDatum (H : Heisenberg W) : TauCeti.HeisenbergDatum W where
  toFun := H.β
  map_add_left' := H.add_left
  map_add_right' := H.add_right
  apply_self' := H.self_eq_one
  norm_apply' := H.norm_eq_one
  continuous_uncurry' := H.cont

private instance IsVacuum.toTauCeti [MeasurableSpace W] {H : Heisenberg W} {μ : Measure W}
    {e : W → ℂ} [he : H.IsVacuum μ e] : H.toDatum.IsVacuum μ e where
  continuous := he.cont
  integrable := he.integrable
  apply_zero := he.apply_zero
  apply_neg := he.apply_neg
  conj_apply := he.conj_apply
  integral_mul_apply := he.twisted_conv

private def MultiplierAction.toTauCeti [MeasurableSpace W] {H : Heisenberg W} {μ : Measure W}
    {e : W → ℂ} {G : Type*} [Group G] [TopologicalSpace G] [DistribMulAction G W]
    {c : G → G → ℂ} (B : H.MultiplierAction μ e G c) : H.toDatum.Multiplier μ G where
  toFun := B.Δ
  apply_smul_smul := B.beta_smul
  measurePreserving_smul := B.measurePreserving
  continuous_toFun := B.continuous_delta
  map_one' := B.Δ_one
  map_inv' := B.Δ_inv

private lemma MultiplierAction.toTauCeti_cocycle [MeasurableSpace W] {H : Heisenberg W}
    {μ : Measure W} {e : W → ℂ} {G : Type*} [Group G] [TopologicalSpace G] [DistribMulAction G W]
    {c : G → G → ℂ} (B : H.MultiplierAction μ e G c) (g h : G) :
    B.toTauCeti.cocycle e g h = c g h := by
  rw [TauCeti.HeisenbergDatum.Multiplier.cocycle_def]
  exact B.cocycle g h

variable [MeasurableSpace W] [IsTopologicalAddGroup W] [BorelSpace W]
  [SecondCountableTopology W] {H : Heisenberg W} {μ : Measure W} [μ.IsAddHaarMeasure]
  {e : W → ℂ} [he : H.IsVacuum μ e]

private def IsVacuum.modelEquiv :
    IsVacuum.Model H ≃ₗᵢ[ℂ] TauCeti.ReproducingModel H.toDatum μ e where
  toFun v := TauCeti.ReproducingModel.mk (fun x ↦ v x) v.integrable v.integral_mul_beta_mul_eq
  invFun v := ⟨v, v.integrable, v.integral_mul_kernel⟩
  left_inv v := Subtype.ext <| funext fun x ↦ TauCeti.ReproducingModel.mk_apply ..
  right_inv v := TauCeti.ReproducingModel.ext fun x ↦ TauCeti.ReproducingModel.mk_apply ..
  map_add' u v := TauCeti.ReproducingModel.ext fun x ↦ by
    rw [TauCeti.ReproducingModel.add_apply]
    exact (TauCeti.ReproducingModel.mk_apply ..).trans <|
      congrArg₂ (· + ·) (TauCeti.ReproducingModel.mk_apply ..).symm
        (TauCeti.ReproducingModel.mk_apply ..).symm
  map_smul' c v := TauCeti.ReproducingModel.ext fun x ↦ by
    rw [TauCeti.ReproducingModel.smul_apply]
    exact (TauCeti.ReproducingModel.mk_apply ..).trans <|
      congrArg (c * ·) (TauCeti.ReproducingModel.mk_apply ..).symm
  norm_map' v := by
    rw [TauCeti.ReproducingModel.norm_eq_integral_norm, IsVacuum.norm_eq_integral_norm]
    exact integral_congr_ae (.of_forall fun x ↦ congrArg norm (TauCeti.ReproducingModel.mk_apply ..))

omit [μ.IsAddHaarMeasure] in
private lemma IsVacuum.modelEquiv_apply (v : IsVacuum.Model H) (x : W) :
    (IsVacuum.modelEquiv (he := he) v) x = v x :=
  TauCeti.ReproducingModel.mk_apply ..

omit [μ.IsAddHaarMeasure] in
private lemma IsVacuum.modelEquiv_symm_apply
    (v : TauCeti.ReproducingModel H.toDatum μ e) (x : W) :
    (IsVacuum.modelEquiv (he := he)).symm v x = v x :=
  rfl

omit [μ.IsAddHaarMeasure] in
private lemma IsVacuum.modelEquiv_vacElem :
    IsVacuum.modelEquiv (he := he) (IsVacuum.vacElem (he := he)) =
      TauCeti.ReproducingModel.vacuum :=
  TauCeti.ReproducingModel.ext fun x ↦ by
    rw [IsVacuum.modelEquiv_apply, TauCeti.ReproducingModel.vacuum_apply, IsVacuum.vacElem_apply]

private lemma IsVacuum.modelEquiv_heisenbergOp (x : W) (v : IsVacuum.Model H) :
    IsVacuum.modelEquiv (he := he) (IsVacuum.heisenbergOp x v) =
      TauCeti.ReproducingModel.heisenbergRep x (IsVacuum.modelEquiv (he := he) v) :=
  TauCeti.ReproducingModel.ext fun y ↦ by
    rw [IsVacuum.modelEquiv_apply, TauCeti.ReproducingModel.heisenbergRep_apply,
      IsVacuum.heisenbergOp_apply, IsVacuum.modelEquiv_apply]
    rfl

omit [μ.IsAddHaarMeasure] in
private lemma IsVacuum.modelInner_eq_innerSL (v w : IsVacuum.Model H) :
    IsVacuum.modelInner v w =
      TauCeti.ReproducingModel.innerSL (IsVacuum.modelEquiv (he := he) v)
        (IsVacuum.modelEquiv (he := he) w) := by
  rw [IsVacuum.modelInner_apply, TauCeti.ReproducingModel.innerSL_apply]
  simp_rw [IsVacuum.modelEquiv_apply]

omit [μ.IsAddHaarMeasure] in
private lemma IsVacuum.modelEquiv_integrated
    {W₁ : Type*} [AddCommGroup W₁] [TopologicalSpace W₁] [MeasurableSpace W₁]
    [IsTopologicalAddGroup W₁] [BorelSpace W₁] [SecondCountableTopology W₁]
    {H₁ : Heisenberg W₁} {μ₁ : Measure W₁} [μ₁.IsAddHaarMeasure]
    {e₁ : W₁ → ℂ} [he₁ : H₁.IsVacuum μ₁ e₁]
    (R : H₁.Rep (IsVacuum.Model H))
    (ϱ : H₁.toDatum.Representation (TauCeti.ReproducingModel H.toDatum μ e))
    (hR : ∀ y u, IsVacuum.modelEquiv (he := he) (R.ρ y u) =
      ϱ y (IsVacuum.modelEquiv (he := he) u))
    (v : IsVacuum.Model H₁) (u : IsVacuum.Model H) :
    IsVacuum.modelEquiv (he := he) (R.integrated v u) =
      ϱ.integrated μ₁ e₁ (IsVacuum.modelEquiv (he := he₁) v)
        (IsVacuum.modelEquiv (he := he) u) := by
  have h1 := R.map_integrated_eq_integral
    (IsVacuum.modelEquiv (he := he)).toLinearIsometry.toContinuousLinearMap v u
  rw [TauCeti.HeisenbergDatum.Representation.integrated_apply]
  simpa only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    hR, IsVacuum.modelEquiv_apply] using h1

end Bridges

end New.Heisenberg

/-!
## Weil operators: cocycle relation, unitarity and continuity
-/

namespace New.Heisenberg.IsVacuum

open MeasureTheory Heisenberg.Rep ContinuousLinearMap

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W]
  {H : Heisenberg W} [MeasurableSpace W] [IsTopologicalAddGroup W] [BorelSpace W]
  [SecondCountableTopology W] {μ : Measure W} [μ.IsAddHaarMeasure]
  {e : W → ℂ} [he : IsVacuum H μ e]
  {G : Type*} [Group G] [TopologicalSpace G] [DistribMulAction G W] [ContinuousSMul G W]
  {c : G → G → ℂ} (B : H.MultiplierAction μ e G c) (A : H.MultiplierAction μ e G) (g h k : G)
  (x : W) (v w : Model H)

/-! ### The operators of an action with a cocycle -/

/-- The Weil operator of `g` for the action `B`: the operator v ↦ Δ(g) ∫ v(y) ρ(g • y) vac dμ(y) on
the model space, where `Δ = B.Δ`, `ρ = heisenbergOp` and `vac = vacElem`. The integral is the
integrated action of `v` on `vac` for the representation `y ↦ ρ (g • y)`
(`New.Heisenberg.Rep.moveBy`). -/
def weilOp : Model H →L[ℂ] Model H := B.Δ g • (heisenbergRep.moveBy B g).integrated.flip vacElem

private lemma modelEquiv_weilOp :
    modelEquiv (he := he) (weilOp B g v) =
      TauCeti.ReproducingModel.weilOp e B.toTauCeti g (modelEquiv (he := he) v) := by
  refine TauCeti.ReproducingModel.ext fun x ↦ ?_
  rw [modelEquiv_apply, TauCeti.ReproducingModel.weilOp_apply]
  simp only [weilOp, _root_.smul_apply, flip_apply, smul_apply, integrated_apply_eq_integral,
    moveBy, heisenbergOp_apply, vacElem_apply, modelEquiv_apply]
  rfl

/-- Let `e` be a vacuum for the Heisenberg datum `H` and Haar measure `μ`, and let `Model H` be the
space of integrable `v` with v(x) = ∫ v(y) β(y,x) e(x−y) dμ(y). Then the pairing ∫ conj(e) v dμ
(`modelInner`) of the vacuum `vacElem` (the function `e` itself) with any `v` in `Model H` equals
v(0). -/
@[simp]
lemma modelInner_vacElem : he.modelInner vacElem v = v 0 := by
  rw [modelInner_eq_innerSL, modelEquiv_vacElem, TauCeti.ReproducingModel.innerSL_vacuum,
    modelEquiv_apply]

/-- The cocycle relation: the product of the Weil operators of (gh)⁻¹, g and h, in this order, is
the scalar c(g, h). -/
lemma weilOp_inv_mul_weilOp_mul_weilOp : weilOp B (g * h)⁻¹ * weilOp B g * weilOp B h = c g h •
  1 := by
  ext1 v
  apply (modelEquiv (he := he)).injective
  have hτ := DFunLike.congr_fun
    (TauCeti.ReproducingModel.weilOp_inv_mul_weilOp_mul_weilOp (e := e) B.toTauCeti g h)
    (modelEquiv (he := he) v)
  simpa only [mul_apply_eq_comp, modelEquiv_weilOp, B.toTauCeti_cocycle,
    _root_.smul_apply, one_apply_eq_self, map_smul] using hτ

private lemma weilOp_one_aux : weilOp B 1 = 1 := by
  ext1 v
  apply (modelEquiv (he := he)).injective
  have hτ := DFunLike.congr_fun
    (TauCeti.ReproducingModel.weilOp_one (e := e) B.toTauCeti) (modelEquiv (he := he) v)
  simpa only [modelEquiv_weilOp, one_apply_eq_self] using hτ

private lemma weilOp_mul_aux (hc_one : ∀ g : G, c g 1 = 1) (h : G) :
    weilOp B g * weilOp B h = c g h • weilOp B (g * h) := by
  ext1 v
  apply (modelEquiv (he := he)).injective
  have hτ := DFunLike.congr_fun
    (TauCeti.ReproducingModel.weilOp_mul (e := e) B.toTauCeti g h
      fun k ↦ by rw [B.toTauCeti_cocycle]; exact hc_one k)
    (modelEquiv (he := he) v)
  simpa only [mul_apply_eq_comp, modelEquiv_weilOp, B.toTauCeti_cocycle,
    _root_.smul_apply, map_smul] using hτ

/-- If c(g, 1) = 1, the Weil operator `weilOp B g` preserves the inner product
`New.Heisenberg.IsVacuum.modelInner` (v, w) ↦ ∫ conj(v) w dμ of the model space. -/
lemma modelInner_weilOp (hc_one : c g 1 = 1) :
    modelInner (weilOp B g v) (weilOp B g w) = modelInner v w := by
  rw [modelInner_eq_innerSL, modelEquiv_weilOp, modelEquiv_weilOp,
    TauCeti.ReproducingModel.innerSL_weilOp B.toTauCeti g _ _
      (by rw [B.toTauCeti_cocycle]; exact hc_one),
    ← modelInner_eq_innerSL]

/-- For an action `B` with cocycle c such that c(g, 1) = 1 for all g, the subgroup of those s in G
with c(g, s) = 1 for every g. -/
def cocycleRadical (h1 : ∀ g : G, c g 1 = 1) : Subgroup G where
  carrier := {s : G | ∀ g : G, c g s = 1}
  one_mem' := h1
  mul_mem' {s t} hs ht g := by
    have h1' : ∀ g : G, B.toTauCeti.cocycle e g 1 = 1 := fun g ↦ by
      rw [B.toTauCeti_cocycle]; exact h1 g
    have hmem := (TauCeti.ReproducingModel.cocycleRadical (e := e) B.toTauCeti h1').mul_mem
      ((TauCeti.ReproducingModel.mem_cocycleRadical ..).mpr fun k ↦ by
        rw [B.toTauCeti_cocycle]; exact hs k)
      ((TauCeti.ReproducingModel.mem_cocycleRadical ..).mpr fun k ↦ by
        rw [B.toTauCeti_cocycle]; exact ht k)
    rw [TauCeti.ReproducingModel.mem_cocycleRadical] at hmem
    simpa only [B.toTauCeti_cocycle] using hmem g
  inv_mem' {s} hs g := by
    have h1' : ∀ g : G, B.toTauCeti.cocycle e g 1 = 1 := fun g ↦ by
      rw [B.toTauCeti_cocycle]; exact h1 g
    have hmem := (TauCeti.ReproducingModel.cocycleRadical (e := e) B.toTauCeti h1').inv_mem
      ((TauCeti.ReproducingModel.mem_cocycleRadical ..).mpr fun k ↦ by
        rw [B.toTauCeti_cocycle]; exact hs k)
    rw [TauCeti.ReproducingModel.mem_cocycleRadical] at hmem
    simpa only [B.toTauCeti_cocycle] using hmem g

/-! ### The Weil representation -/

/-- The Weil representation of an action `A` with cocycle 1: the homomorphism
g ↦ (v ↦ Δ(g) ∫ v(y) ρ(g • y) vac dμ(y)) from G to the bounded operators on the model space, whose
value at g is `weilOp A g`. -/
def weilRep : G →* Model H →L[ℂ] Model H where
  toFun := weilOp A
  map_one' := by exact weilOp_one_aux A
  map_mul' g h := by
    simpa only [Pi.one_apply, one_smul] using (weilOp_mul_aux A g (fun _ ↦ rfl) h).symm

private lemma modelEquiv_weilRep :
    modelEquiv (he := he) (weilRep A g v) =
      TauCeti.ReproducingModel.weilRep e A.toTauCeti (fun g h ↦ A.toTauCeti_cocycle g h) g
        (modelEquiv (he := he) v) := by
  rw [TauCeti.ReproducingModel.weilRep_apply_eq]
  exact modelEquiv_weilOp A g v

/-- Let `e` be a vacuum for `H` and `μ`, with model space `Model H` of integrable `v` satisfying
v(x) = ∫ v(y) β(y,x) e(x−y) dμ(y). Let `A` be an action of `G` on `W` that preserves β and μ and has
multiplier Δ and cocycle 1. Then each Weil operator `weilRep A g`, v ↦ Δ(g) ∫ v(y) ρ(g • y) e dμ(y),
preserves the pairing `modelInner` (v, w) = ∫ conj(v) w dμ. -/
lemma modelInner_weilRep : modelInner (weilRep A g v) (weilRep A g w) = modelInner v w := by
  rw [modelInner_eq_innerSL, modelEquiv_weilRep, modelEquiv_weilRep,
    TauCeti.ReproducingModel.innerSL_weilRep, ← modelInner_eq_innerSL]

attribute [simp] weilOp modelInner_weilRep

/-- The Weil operator of `g` intertwines ρ(x) with ρ(g • x): ω(g) ρ(x) v = ρ(g • x) ω(g) v. Here
ρ(x) is `heisenbergOp x`, v ↦ (z ↦ β(x,z) v(z − x)), acting on the model space of the vacuum `e`.
`A` is an action of `G` on `W` that preserves β and μ and has multiplier Δ and cocycle 1. -/
lemma weilRep_heisenbergOp :
    weilRep A g (heisenbergOp x v) = heisenbergOp (g • x) (weilRep A g v) := by
  apply (modelEquiv (he := he)).injective
  rw [modelEquiv_weilRep, modelEquiv_heisenbergOp, modelEquiv_heisenbergOp, modelEquiv_weilRep,
    TauCeti.ReproducingModel.weilRep_heisenbergRep]

/-- The Weil operator of `g` sends `v` to Δ(g) ∫ v(g⁻¹ • y) ρ(y) vac dμ(y). -/
lemma weilRep_eq_integral :
    weilRep A g v = A.Δ g • ∫ y : W, v (g⁻¹ • y) • heisenbergOp y vacElem ∂μ := by
  -- Substitute `y ↦ g • y`, which preserves `μ`.
  rw [← (A.measurePreserving g).integral_comp' (f := .smul g)]
  simp only [MeasurableEquiv.smul_apply, inv_smul_smul]
  simp [weilRep, Rep.integrated_apply, Rep.moveBy]

/-- Let `A` be a multiplier action of `G` on the vacuum datum (`H`, `μ`, `e`) with cocycle 1 and
multiplier `A.Δ`, and let ω = `weilRep A` be its Weil representation on the model space of `e`. If
`g` preserves the vacuum function, that is e(g • y) = e(y) for all `y`, then `g` acts by
substitution up to its multiplier: for every model vector `v`, `(ω g v) x = Δ g * v (g⁻¹ x)`. -/
lemma weilRep_apply_of_vacuum_smul (hg : ∀ y : W, e (g • y) = e y) (x : W) :
    weilRep A g v x = A.Δ g * v (g⁻¹ • x) := by
  rw [← modelEquiv_apply, modelEquiv_weilRep,
    TauCeti.ReproducingModel.weilRep_apply_of_vacuum A.toTauCeti g x _ _ hg, modelEquiv_apply]
  rfl

/-- Let e be a vacuum for β and μ, and let `A` be a multiplier action of G on W with trivial
cocycle, that is, an action preserving β and μ with multiplier Δ. Let ω = `weilRep A` be the Weil
representation on `Model H` (the integrable v with v(x) = ∫ v(y) β(y,x) e(x−y) dμ(y)), given by
ω(g)v = Δ(g) ∫ v(y) ρ(g • y) e dμ(y). Then the overlap ⟨vac, ω(g) vac⟩ = (ω(g) vac)(0) of the Weil
operator of `g` is the inverse of conj Δ(g): conj Δ(g) · (ω(g) e)(0) = 1. -/
lemma conj_delta_mul_weilRep_vacElem : starRingEnd ℂ (A.Δ g) * weilRep A g vacElem 0 = 1 := by
  rw [← modelEquiv_apply, modelEquiv_weilRep, modelEquiv_vacElem]
  exact TauCeti.ReproducingModel.conj_mul_weilRep_vacuum_apply_zero A.toTauCeti g
    (fun g h ↦ A.toTauCeti_cocycle g h)

/-- For a multiplier action `A` of `G` on `W` with cocycle 1, preserving β and `μ`, with vacuum `e`,
consider the Weil operator `weilRep A g` on the model space `Model H`, which carries the L¹ norm.
Its operator norm is at most the norm of `he.vacElem` (the vacuum `e` as an element of the model
space) times the modulus of the complex multiplier `A.Δ g`. -/
lemma norm_weilRep_le : ‖weilRep A g‖ ≤ ‖he.vacElem‖ * ‖A.Δ g‖ := by
  refine opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hτ := TauCeti.ReproducingModel.norm_weilRep_le A.toTauCeti g
    (fun g h ↦ A.toTauCeti_cocycle g h)
  have hv := (le_opNorm _ (modelEquiv (he := he) v)).trans
    (mul_le_mul_of_nonneg_right hτ (norm_nonneg _))
  rw [← modelEquiv_weilRep, ← modelEquiv_vacElem, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map] at hv
  exact hv

/-- Let e be a vacuum for β and μ, and let `A` be a multiplier action of G on W with trivial
cocycle, that is, a continuous action preserving β and μ with multiplier Δ. For a first countable
group `G`, the map (g, v) ↦ `weilRep A g v` on `G × Model H` is continuous, where ω(g)v = Δ(g) ∫
v(y) ρ(g • y) e dμ(y) and `Model H` is the space of integrable v with v(x) = ∫ v(y) β(y,x) e(x−y)
dμ(y), with the L¹ norm. -/
@[fun_prop]
lemma continuous_weilRep [FirstCountableTopology G] :
    Continuous ↿(fun (g : G) (v : Model H) ↦ weilRep A g v) := by
  have hτ := TauCeti.ReproducingModel.continuous_weilRep A.toTauCeti
    (fun g h ↦ A.toTauCeti_cocycle g h)
  have hcomp : Continuous fun p : G × Model H ↦
      (modelEquiv (he := he)).symm
        (TauCeti.ReproducingModel.weilRep e A.toTauCeti (fun g h ↦ A.toTauCeti_cocycle g h) p.1
          (modelEquiv (he := he) p.2)) :=
    (modelEquiv (he := he)).symm.continuous.comp
      (hτ.comp (continuous_fst.prodMk ((modelEquiv (he := he)).continuous.comp continuous_snd)))
  refine hcomp.congr fun ⟨g, v⟩ ↦ ?_
  rw [← modelEquiv_weilRep, LinearIsometryEquiv.symm_apply_apply]
  rfl

attribute [irreducible] weilRep

end New.Heisenberg.IsVacuum

/-!
## Orthogonal sums, tensor products of model vectors and Wiener's bound
-/

namespace New.Heisenberg

open MeasureTheory Heisenberg.Rep IsVacuum Measure ENNReal Set MultiplierAction

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W]
  {H : Heisenberg W} [MeasurableSpace W] [IsTopologicalAddGroup W] [BorelSpace W]
  [SecondCountableTopology W] {μ : Measure W} [μ.IsAddHaarMeasure] {e : W → ℂ}
  {W₁ : Type*} [AddCommGroup W₁] [TopologicalSpace W₁]
  {H₁ : Heisenberg W₁} [MeasurableSpace W₁] [IsTopologicalAddGroup W₁] [BorelSpace W₁]
  [SecondCountableTopology W₁] {μ₁ : Measure W₁} [μ₁.IsAddHaarMeasure] {e₁ : W₁ → ℂ}
  {W₂ : Type*} [AddCommGroup W₂] [TopologicalSpace W₂]
  {H₂ : Heisenberg W₂} [MeasurableSpace W₂] [IsTopologicalAddGroup W₂] [BorelSpace W₂]
  [SecondCountableTopology W₂] {μ₂ : Measure W₂} [μ₂.IsAddHaarMeasure] {e₂ : W₂ → ℂ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- An isomorphism φ: W₁ × W₂ → W of topological groups under which the bicharacter of H and the
function e are the products of those of the factors (β₁β₂, e₁e₂). -/
structure OrthogonalSum (H : Heisenberg W) (H₁ : Heisenberg W₁) (H₂ : Heisenberg W₂) (e : W → ℂ)
    [IsVacuum H₁ μ₁ e₁] [IsVacuum H₂ μ₂ e₂] where
  /-- The isomorphism of topological groups from `W₁ × W₂` onto `W`. -/
  equiv : W₁ × W₂ ≃ₜ+ W
  /-- Along `equiv`, the cocycle of `H` is the product of the cocycles of `H₁` and `H₂`. -/
  beta_equiv (x y : W₁ × W₂) : β H (equiv x) (equiv y) = β H₁ x.1 y.1 * β H₂ x.2 y.2
  /-- Along `equiv`, the function `e` is the product of the two vacua `e₁` and `e₂`. -/
  vac_equiv (x : W₁ × W₂) : e (equiv x) = e₁ x.1 * e₂ x.2

variable (R : Rep H X) [IsVacuum H₁ μ₁ e₁] [IsVacuum H₂ μ₂ e₂]
  (S : H.OrthogonalSum H₁ H₂ e) [he : H.IsVacuum μ e]
  (v : Model H₁) (w : Model H₂) (x : W) (f : X)

/-! ### Wiener's bound -/

/-- Wiener's bound. Let `T` be a bounded map from the model space of the vacuum `e` to a space `X`,
and let `W` act on the model space by `ρ = heisenbergOp`. Assume that a vector `u` has `u 0 ≠ 0`,
that `W₁` is Hausdorff, that `κ : W₁ → W` is a continuous homomorphism, and that
`‖T ρ(z + κ x) u‖ = ‖g (t z + x)‖` for all `z` in `W` and `x` in `W₁`, with an integrable `g` on
`W₁` and some function `t : W → W₁`. Then there are a compact set `B` in `W₁` and a constant `M`
with the following property. For every additive group `I`, every homomorphism `φ : I → W₁` and
every `v`, the sum over `i` of `‖T ρ(κ (φ i)) v‖` is at most `M ‖v‖` times the number of `i` with
`φ i ∈ B`. -/
lemma IsVacuum.wiener_bound [LocallyCompactSpace W] [LocallyCompactSpace W₁]
    [T2Space W₁] (T : Model H →L[ℂ] X) {u : Model H} (hu : u 0 ≠ 0)
    (κ : W₁ →ₜ+ W) {g : W₁ → X} (hg : Integrable g μ₁) (t : W → W₁)
    (h_enorm_eq : ∀ (z : W) (x : W₁), ‖T (heisenbergOp (z + κ x) u)‖ₑ = ‖g (t z + x)‖ₑ) :
    ∃ B : Set W₁,
      IsCompact B ∧
      ∃ M : NNReal, ∀ {I : Type*} [AddGroup I] (φ : I →+ W₁) (v : Model H),
        ∑' i : I, ‖T (heisenbergOp (κ (φ i)) v)‖ₑ ≤ (φ ⁻¹' B).encard * M * ‖v‖ₑ := by
  obtain ⟨B, hB, M, hM⟩ := TauCeti.ReproducingModel.exists_isCompact_tsum_enorm_le
    (T ∘L (modelEquiv (he := he)).symm.toLinearIsometry.toContinuousLinearMap)
    (u := modelEquiv (he := he) u) (by simpa only [modelEquiv_apply] using hu)
    κ hg t (fun z x ↦ by
      rw [← modelEquiv_heisenbergOp]
      simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_apply_apply] using
        h_enorm_eq z x)
  refine ⟨B, hB, M, fun {I} _ φ v ↦ ?_⟩
  have h := hM φ (modelEquiv (he := he) v)
  have hnorm : ‖modelEquiv (he := he) v‖ₑ = ‖v‖ₑ := by
    simp only [← ofReal_norm, LinearIsometryEquiv.norm_map]
  simpa only [← modelEquiv_heisenbergOp, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.symm_apply_apply, hnorm] using h

/-! ### Tensor products along a splitting -/

/-- For a representation `R` of `H` on `X` and an orthogonal splitting `S` with `φ = S.equiv`, the
representation x ↦ R.ρ(φ(x, 0)) of `H₁` on `X`. -/
@[local simp]
def Rep.left : H₁.Rep X where
  ρ x := R.ρ (S.equiv (x, 0))
  mul := by simp [mul, OrthogonalSum.beta_equiv, ← map_add]
  norm_map := by simp [norm_map]
  cont := by fun_prop

/-- For a representation `R` of `H` on `X` and an orthogonal splitting `S` with `φ = S.equiv`, the
representation x ↦ R.ρ(φ(0, x)) of `H₂` on `X`. -/
@[local simp]
def Rep.right : H₂.Rep X where
  ρ x := R.ρ (S.equiv (0, x))
  mul := by simp [mul, OrthogonalSum.beta_equiv, ← map_add]
  norm_map := by simp [norm_map]
  cont := by fun_prop

namespace OrthogonalSum

private def toTauCeti : H.toDatum.OrthogonalSum H₁.toDatum H₂.toDatum e e₁ e₂ where
  equiv := S.equiv
  apply_equiv_equiv := S.beta_equiv
  vacuum_equiv := S.vac_equiv

/-- The tensor product of model vectors, a bounded bilinear map
`Model H₁ →L[ℂ] Model H₂ →L[ℂ] Model H`. With `φ = S.equiv`, it sends `v`, `w` to the iterated
integral `∫ v(y₁) ρ(φ(y₁, 0)) (∫ w(y₂) ρ(φ(0, y₂)) e dμ₂) dμ₁`, where `ρ` acts on the model space of
`e`. As a function it is `φ(x₁, x₂) ↦ v x₁ * w x₂`, see
`New.Heisenberg.OrthogonalSum.tmul_apply`. -/
noncomputable def tmul : Model H₁ →L[ℂ] Model H₂ →L[ℂ] Model H :=
  ((heisenbergRep.left S).integrated.flip ∘L (heisenbergRep.right S).integrated.flip vacElem).flip

/-- Let `S` split `H` along `S.equiv : W₁ × W₂ ≃ W`, with `e` the product of the vacua `e₁` (for
`μ₁`) and `e₂` (for `μ₂`). Then `e` is a vacuum for `H` and the image of `μ₁ × μ₂` under
`S.equiv`. -/
lemma isVacuum [LocallyCompactSpace W₁] [LocallyCompactSpace W₂] :
    H.IsVacuum ((μ₁.prod μ₂).map S.equiv) e := by
  have hτ := S.toTauCeti.isVacuum (IsVacuum.toTauCeti (he := inferInstance))
    (IsVacuum.toTauCeti (he := inferInstance))
  exact ⟨hτ.continuous, hτ.apply_zero, hτ.apply_neg, hτ.conj_apply, hτ.integral_mul_apply,
    hτ.integrable⟩

/-- A vacuum fixes the normalisation of the Haar measure, so `S.equiv` carries `μ₁ × μ₂` to `μ`. -/
lemma measurePreserving_equiv [LocallyCompactSpace W] [LocallyCompactSpace W₁]
    [LocallyCompactSpace W₂] : MeasurePreserving S.equiv (μ₁.prod μ₂) μ :=
  S.toTauCeti.measurePreserving_equiv

omit [CompleteSpace X] in
lemma integral_eq_integral_prod [LocallyCompactSpace W] [LocallyCompactSpace W₁]
    [LocallyCompactSpace W₂] (f : W → X) :
    ∫ x : W, f x ∂μ = ∫ x : W₁ × W₂, f (S.equiv x) ∂μ₁.prod μ₂ :=
  S.toTauCeti.integral_eq_integral_prod f

omit [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure] in
/-- Let `S` be an orthogonal sum, that is, an isomorphism φ = `S.equiv` : W₁ × W₂ → W of topological
groups under which β and e are the products β₁β₂ and e₁e₂. Let v and w lie in the model spaces of e₁
and e₂, the integrable functions reproduced by e₁ and e₂. Read through φ, the tensor product
`S.tmul v w` is the function (x₁, x₂) ↦ v x₁ * w x₂, so its value at x is
v((φ⁻¹x).1) · w((φ⁻¹x).2). -/
@[local simp]
lemma tmul_apply : S.tmul v w x = v (S.equiv.symm x).1 * w (S.equiv.symm x).2 := by
  obtain ⟨⟨a, b⟩, rfl⟩ := S.equiv.surjective x
  have h_kernel (y₁ : W₁) (y₂ : W₂) :
      (heisenbergRep.left S).ρ y₁ ((heisenbergRep.right S).ρ y₂ vacElem) (S.equiv (a, b)) =
        H₁.β y₁ a * e₁ (a - y₁) * (H₂.β y₂ b * e₂ (b - y₂)) := by
    simp [mul, beta_equiv, ← map_add, ← map_sub, vac_equiv, mul_mul_mul_comm]
  have h_inner (y₂ : W₂) :
      (heisenbergRep.left S).integrated v ((heisenbergRep.right S).ρ y₂ vacElem) (S.equiv (a, b)) =
        v a * (H₂.β y₂ b * e₂ (b - y₂)) := by
    rw [← valueAt_apply, map_integrated_eq_integral, ← v.integral_mul_beta_mul_eq a,
      ← integral_mul_const]
    simp_rw [valueAt_apply, h_kernel, smul_eq_mul, mul_assoc]
  rw [S.equiv.symm_apply_apply]
  calc S.tmul v w (S.equiv (a, b))
    _ = ∫ y₂ : W₂, w y₂ * (heisenbergRep.left S).integrated v
          ((heisenbergRep.right S).ρ y₂ vacElem) (S.equiv (a, b)) ∂μ₂ :=
      (heisenbergRep.right S).map_integrated_eq_integral
        (valueAt (S.equiv (a, b)) ∘L (heisenbergRep.left S).integrated v) w vacElem
    _ = v a * ∫ y₂ : W₂, w y₂ * (H₂.β y₂ b * e₂ (b - y₂)) ∂μ₂ := by
      simp_rw [h_inner, ← integral_const_mul, mul_left_comm (v a)]
    _ = v a * w b := by rw [w.integral_mul_beta_mul_eq b]

omit [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure] in
private lemma modelEquiv_tmul :
    modelEquiv (he := he) (S.tmul v w) =
      S.toTauCeti.tmul μ (modelEquiv v) (modelEquiv w) :=
  TauCeti.ReproducingModel.ext fun x ↦ by
    rw [modelEquiv_apply, S.tmul_apply, S.toTauCeti.tmul_apply, modelEquiv_apply, modelEquiv_apply]
    rfl

open scoped ComplexConjugate in
/-- Let `S` be an orthogonal sum, that is, an isomorphism φ: W₁ × W₂ → W of topological groups under
which β and e are the products β₁β₂ and e₁e₂. The tensor product `S.tmul` of model vectors (elements
of the reproducing spaces of e₁ and e₂) is multiplicative for the inner products ⟨v, w⟩ = ∫ conj(v)
w dμ: `⟨v ⊗ w, v' ⊗ w'⟩ = ⟨v, v'⟩ ⟨w, w'⟩`. -/
lemma modelInner_tmul [LocallyCompactSpace W] [LocallyCompactSpace W₁]
    [LocallyCompactSpace W₂] (v v' : Model H₁) (w w' : Model H₂) :
    modelInner (S.tmul v w) (S.tmul v' w') = modelInner v v' * modelInner w w' := by
  rw [modelInner_eq_innerSL, modelInner_eq_innerSL, modelInner_eq_innerSL,
    S.modelEquiv_tmul, S.modelEquiv_tmul, S.toTauCeti.innerSL_tmul]

/-- The product rule for the Weil representation of an orthogonal sum. Identify `W` with
`W₁ × W₂` by `S.equiv`, and let `A`, `A₁`, `A₂` be actions with cocycle 1 of groups `G`, `G₁`,
`G₂` on `W`, `W₁`, `W₂`. If `g` acts as `(g₁, g₂)` and its multiplier is the product of theirs,
then the Weil operator of `g` is the tensor product of those of `g₁` and `g₂`. -/
lemma weilRep_tmul [LocallyCompactSpace W] [LocallyCompactSpace W₁]
    [LocallyCompactSpace W₂] {G G₁ G₂ : Type*} [Group G] [TopologicalSpace G]
    [DistribMulAction G W] [ContinuousSMul G W] [Group G₁] [TopologicalSpace G₁]
    [DistribMulAction G₁ W₁] [ContinuousSMul G₁ W₁] [Group G₂] [TopologicalSpace G₂]
    [DistribMulAction G₂ W₂] [ContinuousSMul G₂ W₂] (A : H.MultiplierAction μ e G)
    (A₁ : H₁.MultiplierAction μ₁ e₁ G₁) (A₂ : H₂.MultiplierAction μ₂ e₂ G₂) {g : G} {g₁ : G₁}
    {g₂ : G₂} (h_delta_eq : Δ A g = Δ A₁ g₁ * Δ A₂ g₂)
    (h_smul_equiv : ∀ x : W₁ × W₂, g • S.equiv x = S.equiv (g₁ • x.1, g₂ • x.2)) (v : Model H₁)
    (w : Model H₂) :
    weilRep A g (S.tmul v w) = S.tmul (weilRep A₁ g₁ v) (weilRep A₂ g₂ w) := by
  apply (modelEquiv (he := he)).injective
  rw [modelEquiv_weilRep, S.modelEquiv_tmul, S.modelEquiv_tmul, modelEquiv_weilRep,
    modelEquiv_weilRep]
  exact S.toTauCeti.weilRep_tmul (modelEquiv v) (modelEquiv w)
    A.toTauCeti A₁.toTauCeti A₂.toTauCeti
    (fun g h ↦ A.toTauCeti_cocycle g h) (fun g h ↦ A₁.toTauCeti_cocycle g h)
    (fun g h ↦ A₂.toTauCeti_cocycle g h) h_delta_eq h_smul_equiv

end OrthogonalSum

/-- Integrating `v ⊗ w` against `R` is integrating `w` against the restriction `R.right S` of `R` to
`W₂`, then `v` against its restriction `R.left S` to `W₁`. -/
lemma Rep.integrated_tmul [LocallyCompactSpace W] [LocallyCompactSpace W₁]
    [LocallyCompactSpace W₂] :
    R.integrated (S.tmul v w) f = (R.left S).integrated v ((R.right S).integrated w f) := by
  -- Rewrite the LHS via Fubini's theorem and simplify the iterated integral on the RHS.
  rw [integrated_apply, (R.left S).integrated_apply, S.integral_eq_integral_prod]
  simp_rw [S.tmul_apply, S.equiv.symm_apply_apply]
  rw [integral_prod (fun x : W₁ × W₂ ↦ (v x.1 * w x.2) • R.ρ (S.equiv x) f)
    ((v.integrable.mul_prod w.integrable).smul_bdd ‖f‖ (by fun_prop) (by simp [norm_map]))]
  simp_rw [map_integrated_eq_integral, ← integral_smul, smul_smul]
  simp [mul, OrthogonalSum.beta_equiv, ← map_add]

namespace OrthogonalSum

omit [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure] in
/-- Let `S` be an orthogonal sum: an isomorphism φ : W₁ × W₂ ≃ W of topological groups under which
β = β₁β₂ and e = e₁e₂. Then the tensor product `S.tmul`, which sends `v`, `w` to the function φ(x₁,
x₂) ↦ v(x₁) w(x₂) in `Model H`, takes the pair of vacua `vacElem` (e₁ and e₂) to the vacuum
`vacElem` (e). -/
lemma tmul_vacElem : S.tmul vacElem vacElem = vacElem := by
  simp [tmul_apply, ← S.vac_equiv, IsVacuum.ext_iff]

/-- Let `S` be an orthogonal sum φ : W₁ × W₂ ≃ W, under which β = β₁β₂ and e = e₁e₂, and let
v ⊗ w = `S.tmul v w` be the model vector φ(x₁, x₂) ↦ v(x₁) w(x₂). Then ρ(x) of `v ⊗ w` is ρ₁(x₁)
v ⊗ ρ₂(x₂) w, where (x₁, x₂) = `S.equiv.symm x` and ρ(x) is `heisenbergOp x`, v ↦ (z ↦ β(x,z)
v(z − x)). -/
lemma heisenbergOp_tmul :
    IsVacuum.heisenbergOp x (S.tmul v w) =
      S.tmul (IsVacuum.heisenbergOp (S.equiv.symm x).1 v)
        (IsVacuum.heisenbergOp (S.equiv.symm x).2 w) := by
  apply (modelEquiv (he := he)).injective
  rw [modelEquiv_heisenbergOp, S.modelEquiv_tmul, S.modelEquiv_tmul, modelEquiv_heisenbergOp,
    modelEquiv_heisenbergOp]
  exact S.toTauCeti.heisenbergRep_tmul (modelEquiv v) (modelEquiv w) x

/-- Restriction of functions to `W₂` along `φ = S.equiv` is a bounded map `r` from the model of `e`
to the model of `e₂`, and ∫ v(y) ρ(φ(y, 0)) u dμ₁(y) = v ⊗ r u for `v` in the model of `e₁` and
`u` in the model of `e`. -/
lemma exists_restriction :
    ∃ r : Model H →L[ℂ] Model H₂,
      (∀ (u : Model H) (b : W₂), r u b = u (S.equiv (0, b))) ∧
      ∀ (v : Model H₁) (u : Model H), (heisenbergRep.left S).integrated v u = S.tmul v (r u) := by
  obtain ⟨r, hr_apply, hr_int⟩ :=
    S.toTauCeti.exists_restriction (μ := μ) (μ₁ := μ₁) (μ₂ := μ₂)
  refine ⟨(modelEquiv (H := H₂)).symm.toLinearIsometry.toContinuousLinearMap ∘L r ∘L
      (modelEquiv (he := he)).toLinearIsometry.toContinuousLinearMap, fun u b ↦ ?_, fun v u ↦ ?_⟩
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.coe_toLinearIsometry,
      modelEquiv_symm_apply, hr_apply (modelEquiv (he := he) u) b, modelEquiv_apply]
    rfl
  · apply (modelEquiv (he := he)).injective
    rw [modelEquiv_integrated (he := he) (heisenbergRep.left S)
        ((TauCeti.ReproducingModel.heisenbergRep (β := H.toDatum) (μ := μ) (e := e)).restrictLeft
          S.toTauCeti)
        (fun y u ↦ by
          rw [TauCeti.HeisenbergDatum.Representation.restrictLeft_apply]
          exact modelEquiv_heisenbergOp (he := he) (S.equiv (y, 0)) u),
      S.modelEquiv_tmul]
    simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply] using
      hr_int (modelEquiv v) (modelEquiv (he := he) u)

end OrthogonalSum

end New.Heisenberg

/-!
## Transport of the model along a linear or conjugate linear isomorphism
-/

section ModelTransport

open MeasureTheory Measure Complex

namespace New.Heisenberg.IsVacuum

variable {W W' : Type*} [AddCommGroup W] [TopologicalSpace W] [MeasurableSpace W]
  [IsTopologicalAddGroup W] [BorelSpace W] [SecondCountableTopology W] [LocallyCompactSpace W]
  [AddCommGroup W'] [TopologicalSpace W'] [MeasurableSpace W'] [IsTopologicalAddGroup W']
  [BorelSpace W']
  {H : Heisenberg W} {μ : Measure W} {e : W → ℂ} {H' : Heisenberg W'} {μ' : Measure W'}
  {e' : W' → ℂ} [IsAddHaarMeasure μ] [IsAddHaarMeasure μ'] [he : IsVacuum H μ e]
  [he' : IsVacuum H' μ' e'] {σ : ℂ →+* ℂ} [RingHomIsometric σ] {φ : W' ≃ₜ+ W}

include he he'

variable (H H') in
/-- Let `e`, `e'` be vacua for the Haar measures `μ`, `μ'`. An isomorphism of topological groups
`φ : W' ≃ W` with `e ∘ φ = e'` carries `μ'` to `μ`. -/
lemma measurePreserving_equiv (hφ : ∀ x : W', e (φ x) = e' x) : MeasurePreserving φ μ' μ :=
  TauCeti.ReproducingModel.measurePreserving_of_vacuum (β := H.toDatum) (β' := H'.toDatum)
    μ μ' hφ

variable (H H') in
/-- Change of variables along an isometric ring map `σ` and a topological group isomorphism
`φ : W' ≃ W` that matches the vacua. -/
lemma map_integral_and_map_vacuum
    (hφ : ∀ x : W', e (φ x) = e' x) :
    (∀ f : W → ℂ, σ (integral μ f) = ∫ x : W', σ (f (φ x)) ∂μ') ∧
      ∀ x : W', σ (e (φ x)) = e' x :=
  ⟨fun f ↦ by
      rw [← (measurePreserving_equiv H H' hφ).integral_comp φ.measurableEmbedding f,
        Complex.map_integral_of_isometric],
    fun x ↦ by rw [hφ, he'.toTauCeti.map_apply σ x]⟩

variable [SecondCountableTopology W']

/-- For a topological isomorphism `φ : W' ≃ W` matching the vacua and, up to `σ`, the
bicharacters, the continuous `σ`-semilinear map `v ↦ σ ∘ v ∘ φ` between the reproducing spaces. -/
noncomputable def transport (hβ : ∀ x y : W', σ (H.β (φ x) (φ y)) = H'.β x y)
    (hφ : ∀ x : W', e (φ x) = e' x) : Model H →SL[σ] Model H' :=
  LinearMap.mkContinuous
    { toFun v :=
        ⟨fun x ↦ σ (v (φ x)),
          by
            let hv := TauCeti.ReproducingModel.transport (β := H.toDatum) (β' := H'.toDatum)
              μ μ' hβ hφ (modelEquiv (he := he) v)
            have heq : (fun x ↦ σ (v (φ x))) = fun x ↦ hv x := funext fun x ↦
              ((TauCeti.ReproducingModel.transport_apply (β := H.toDatum) (β' := H'.toDatum)
                (μ := μ) (μ' := μ') (hβ := hβ) hφ (modelEquiv (he := he) v) x).trans
                (congrArg σ (modelEquiv_apply v (φ x)))).symm
            exact heq ▸ hv.integrable,
          fun x ↦ by
            let hv := TauCeti.ReproducingModel.transport (β := H.toDatum) (β' := H'.toDatum)
              μ μ' hβ hφ (modelEquiv (he := he) v)
            have heq (y : W') : hv y = σ (v (φ y)) :=
              (TauCeti.ReproducingModel.transport_apply (β := H.toDatum) (β' := H'.toDatum)
                (μ := μ) (μ' := μ') (hβ := hβ) hφ (modelEquiv (he := he) v) y).trans
                (congrArg σ (modelEquiv_apply v (φ y)))
            change ∫ y : W', σ (v (φ y)) * (H'.toDatum y x * e' (x - y)) ∂μ' = σ (v (φ x))
            simpa only [heq] using hv.integral_mul_kernel x⟩
      map_add' := by intro u v; ext x; exact map_add σ (u (φ x)) (v (φ x))
      map_smul' := by intro c v; ext x; exact map_mul σ c (v (φ x)) }
    1 fun v ↦ by
      let hv := TauCeti.ReproducingModel.transport (β := H.toDatum) (β' := H'.toDatum)
        μ μ' hβ hφ (modelEquiv (he := he) v)
      have hnorm : ‖hv‖ = ‖modelEquiv (he := he) v‖ :=
        TauCeti.ReproducingModel.norm_transport (β := H.toDatum) (β' := H'.toDatum)
          (μ := μ) (μ' := μ') hβ hφ (modelEquiv (he := he) v)
      have heq (x : W') : hv x = σ (v (φ x)) :=
        (TauCeti.ReproducingModel.transport_apply (β := H.toDatum) (β' := H'.toDatum)
          (μ := μ) (μ' := μ') (hβ := hβ) hφ (modelEquiv (he := he) v) x).trans
          (congrArg σ (modelEquiv_apply v (φ x)))
      refine le_of_eq ?_
      rw [one_mul, ← LinearIsometryEquiv.norm_map (modelEquiv (he := he)) v, ← hnorm,
        norm_eq_integral_norm, TauCeti.ReproducingModel.norm_eq_integral_norm]
      exact integral_congr_ae (.of_forall fun x ↦ congrArg norm (heq x).symm)

/-- The transport of `v` along `φ` takes the value `σ (v (φ x))` at `x`. -/
@[simp]
lemma transport_apply (hβ : ∀ x y : W', σ (H.β (φ x) (φ y)) = H'.β x y)
    (hφ : ∀ x : W', e (φ x) = e' x) (v : Model H) (x : W') :
    transport hβ hφ v x = σ (v (φ x)) := rfl

end New.Heisenberg.IsVacuum

end ModelTransport

end
