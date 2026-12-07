module

import Mathlib.Topology.Algebra.Nonarchimedean.TotallyDisconnected
public import Lib.Adelic.TraceFormula.TestFunction
import TauCeti.RepresentationTheory.Smooth.SliceDescent
import TauCeti.Topology.Algebra.Support

/-!
# Integration over the fibres of a conjugation map

A group `Γ` acts on a group `G` by conjugation through `j : Γ → G`. Let `X` be a slice of a closed
set `C ⊆ G` (`IsSlice`): the map `(g, y) ↦ g y g⁻¹` from `Γ × X` onto `C` is open in the sense of
`IsSlice.eventually_exists_conj_mem`, and its fibres are the orbits of a closed subgroup `H` of `Γ`.
The descent of invariant distributions (`IsInvariantDistribution.eq_zero_of_isImage`) is delegated
to `TauCeti.IsSlice.map_eq_zero_of_integral_eq_zero_of_eq_fiberIntegral`.

## Relation to the literature

Known result: descent of invariant distributions to a slice, after Harish-Chandra.
-/

@[expose] public section

open Set Topology Filter MeasureTheory Pointwise

namespace New
/-! ### Conjugation of test functions -/

variable {G Γ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [Group Γ] [TopologicalSpace Γ]

/-- The action of `Γ` on the test functions on `G` by conjugation through `j : Γ → G`. -/
def TestFunction.conjugate (j : Γ →ₜ* G) : Representation ℂ Γ (TestFunction G) :=
  TestFunction.translate.comp (j.toMonoidHom.prod j.toMonoidHom)

/-- The conjugate of the test function `f` by `g ∈ Γ` through `j : Γ → G` takes the value
`f ((j g)⁻¹ * x * j g)` at `x`. -/
lemma TestFunction.conjugate_apply (j : Γ →ₜ* G) (g : Γ) (f : TestFunction G) (x : G) :
    (conjugate j g f).val x = f.val ((j g)⁻¹ * x * j g) := rfl

/-- The action of `Γ` on the test functions on `G` by conjugation through `j` is smooth: every test
function is fixed by the elements of a neighbourhood of `1`. -/
instance TestFunction.isSmoothRep_conjugate (j : Γ →ₜ* G) :
    IsSmoothRep (conjugate j) where
  eventually_fixed f :=
    ((j.continuous.prodMk j.continuous).tendsto' 1 1 (Prod.ext (map_one j) (map_one j))).eventually
      (IsSmoothRep.eventually_fixed (ρ := TestFunction.translate) f)

/-! ### Test functions on products and on closed subsets -/

section Space

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

/-- The value of a test function at a point, as a linear form. -/
def TestFunction.eval (x : Y) : TestFunction Y →ₗ[ℂ] ℂ :=
  (LinearMap.proj x).comp (TestFunction Y).subtype

/-- `TestFunction.eval x f` is the value `f.val x`. -/
lemma TestFunction.eval_apply (x : Y) (f : TestFunction Y) : eval x f = f.val x := rfl

/-- A test function is locally constant. -/
lemma TestFunction.isLocallyConstant (f : TestFunction Y) : IsLocallyConstant f.val :=
  f.property.1

/-- A test function has compact support. -/
lemma TestFunction.hasCompactSupport (f : TestFunction Y) : HasCompactSupport f.val :=
  f.property.2.1

/-- A test function is integrable for every measure that is finite on compact sets. -/
lemma TestFunction.integrable [MeasurableSpace Y] [OpensMeasurableSpace Y] (f : TestFunction Y)
    (μ : Measure Y) [IsFiniteMeasureOnCompacts μ] : Integrable f.val μ :=
  (isLocallyConstant f).continuous.integrable_of_hasCompactSupport (hasCompactSupport f)

/-- The product `(y, z) ↦ a y * b z` of two test functions. -/
def TestFunction.tensor (a : TestFunction Y) (b : TestFunction Z) : TestFunction (Y × Z) :=
  ⟨fun p : Y × Z ↦ a.val p.1 * b.val p.2,
    ((isLocallyConstant a).comp_continuous continuous_fst).mul
      ((isLocallyConstant b).comp_continuous continuous_snd),
    ((hasCompactSupport a).isCompact.prod (hasCompactSupport b).isCompact).of_isClosed_subset
      (isClosed_tsupport _) (by
        simpa only [smul_eq_mul, mul_comm] using TauCeti.tsupport_snd_smul_fst_subset b.val a.val),
    subset_univ _⟩

/-- The product of the test functions `a` and `b` takes the value `a y * b z` at `(y, z)`. -/
lemma TestFunction.tensor_apply (a : TestFunction Y) (b : TestFunction Z) (y : Y) (z : Z) :
    (tensor a b).val (y, z) = a.val y * b.val z := rfl

/-- The test function `z ↦ Ψ (y, z)`. -/
def TestFunction.partialApply (Ψ : TestFunction (Y × Z)) (y : Y) : TestFunction Z :=
  ⟨fun z : Z ↦ Ψ.val (y, z), (isLocallyConstant Ψ).comp_continuous (.prodMk_right y),
    by exact HasCompactSupport.comp_prodMk_right (hasCompactSupport Ψ) y, subset_univ _⟩

/-- For a test function `Ψ` on `Y × Z`, the function `y ↦ Ψ (y, z)` is integrable for every measure
that is finite on compact sets. -/
lemma TestFunction.integrable_prodMk_left [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (Ψ : TestFunction (Y × Z)) (μ : Measure Y) [IsFiniteMeasureOnCompacts μ] (z : Z) :
    Integrable (fun y : Y ↦ Ψ.val (y, z)) μ :=
  TestFunction.integrable ⟨fun y : Y ↦ Ψ.val (y, z),
    (isLocallyConstant Ψ).comp_continuous (.prodMk_left z),
    HasCompactSupport.comp_prodMk_left (hasCompactSupport Ψ) z, subset_univ _⟩ μ

end Space

/-! ### Invariant distributions -/
open New.TestFunction

/-- `I` is an invariant distribution on `C`: a linear form on the test functions on `G` that is
invariant under conjugation by `Γ` and depends only on the restriction to `C`. -/
structure IsInvariantDistribution (j : Γ →ₜ* G) (C : Set G) (I : TestFunction G →ₗ[ℂ] ℂ) :
    Prop where
  /-- `I` is invariant under conjugation by `Γ`. -/
  map_conjugate : ∀ (g : Γ) (f : TestFunction G), I (conjugate j g f) = I f
  /-- `I` kills the test functions that vanish on `C`. -/
  eq_zero : ∀ f : TestFunction G, (∀ y ∈ C, f.val y = 0) → I f = 0

section Mean

variable {j : Γ →ₜ* G} {C : Set G} {I : TestFunction G →ₗ[ℂ] ℂ}
  {K L : Subgroup Γ} [CompactSpace K] [CompactSpace L]

/-- An invariant distribution `I` on `C`, for conjugation by `Γ` through `j`, takes the same value
at a test function and at the mean of its conjugates over a compact subgroup `L` of `Γ`. -/
lemma IsInvariantDistribution.map_compactMean [IsTopologicalGroup Γ]
    (hI : IsInvariantDistribution j C I)
    (f : TestFunction G) : I (compactMean (conjugate j) L f) = I f :=
  map_compactMean_of_const I fun l _ ↦ hI.map_conjugate l f

/-- Let `κ` be a finite family in `Γ` and `φ` a test function on `G`. Suppose that, for each `k` in
the compact subgroup `K`, the right translates of `φ` by the elements `j (κ i * k)` sum to zero.
Then the mean `ψ` of the conjugates of `φ` over `K` satisfies `∑ i, ψ (x * j (κ i)) = 0`. -/
lemma TestFunction.sum_compactMean_conjugate_eq_zero [IsTopologicalGroup Γ]
    {ι : Type} [Fintype ι] {κ : ι → Γ}
    {φ : TestFunction G} (h_sum : ∀ k ∈ K, ∑ i : ι, translate (1, j (κ i * k)) φ = 0) (x : G) :
    ∑ i : ι, (compactMean (conjugate j) K φ).val (x * j (κ i)) = 0 := by
  have h_mean : (∑ i : ι, eval (x * j (κ i))) (compactMean (conjugate j) K φ) = 0 := by
    refine map_compactMean_of_const _ fun k hk ↦ ?_
    have h_eval : ∑ i : ι, eval ((j k)⁻¹ * x) (translate (1, j (κ i * k)) φ) = 0 := by
      rw [← map_sum, h_sum k hk, map_zero]
    rw [LinearMap.sum_apply, ← h_eval]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [eval_apply, conjugate_apply, translate_apply, inv_one, one_mul, map_mul, mul_assoc]
  simpa only [LinearMap.sum_apply, eval_apply] using h_mean

end Mean

/-! ### Slices, fibre integrals, and descent of invariant distributions -/

/-- `X` is a slice of the closed set `C ⊆ G` for conjugation by `Γ` through `j`: the map
`(g, y) ↦ g y g⁻¹` takes `Γ × X` onto `C`, its fibres are the orbits `{(g h, h⁻¹ y h) | h ∈ H}` of
the closed subgroup `H`, and it is open in the sense of `eventually_exists_conj_mem`. -/
structure IsSlice (j : Γ →ₜ* G) (H : Subgroup Γ) (C X : Set G) : Prop where
  /-- `H` is closed. -/
  isClosed_subgroup : IsClosed (H : Set Γ)
  /-- `C` is closed. -/
  isClosed : IsClosed C
  /-- `C` is the set of the conjugates of the elements of `X`. -/
  mem_iff : ∀ x : G, x ∈ C ↔ ∃ g : Γ, (j g)⁻¹ * x * j g ∈ X
  /-- A conjugate of an element of `X` lies in `X` exactly if the conjugating element is in `H`. -/
  conj_mem_iff : ∀ y ∈ X, ∀ g : Γ, (j g)⁻¹ * y * j g ∈ X ↔ g ∈ H
  /-- For every neighbourhood `O` of `1` in `Γ`, the points of `C` near a point of `X` are conjugate
  into `X` by elements of `O`. -/
  eventually_exists_conj_mem :
    ∀ O ∈ 𝓝 (1 : Γ), ∀ y ∈ X, ∀ᶠ x : G in 𝓝[C] y, ∃ o ∈ O, (j o)⁻¹ * x * j o ∈ X

variable {G Γ : Type} [Group G] [TopologicalSpace G]
  [Group Γ] [TopologicalSpace Γ] [MeasurableSpace Γ]

/-- The integral of `Ψ` over the orbit `{(g h, h⁻¹ y h) | h ∈ H}` of `(g, y)`, for a measure `ν` on
`H`; here `h` acts on `y` through `j`. -/
noncomputable def fiberIntegral (j : Γ →ₜ* G) {H : Subgroup Γ} (ν : Measure H)
    (Ψ : TestFunction (Γ × G)) (g : Γ) (y : G) : ℂ :=
  ∫ h : H, Ψ.val (g * h, (j h)⁻¹ * y * j h) ∂ν

/-- `f` is an image of `Ψ`: its value at `g y g⁻¹`, for `g ∈ Γ` and `y ∈ X`, is the integral of `Ψ`
over the `H`-orbit of `(g, y)`. -/
def IsImage (j : Γ →ₜ* G) {H : Subgroup Γ} (ν : Measure H) (X : Set G) (Ψ : TestFunction (Γ × G))
    (f : TestFunction G) : Prop :=
  ∀ g : Γ, ∀ y ∈ X, f.val (j g * y * (j g)⁻¹) = fiberIntegral j ν Ψ g y

section Main

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [MeasurableSpace Γ]
  {H : Subgroup Γ} [BorelSpace Γ]
  {G : Type} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G] [T2Space G]
  [WeaklyLocallyCompactSpace G] {j : Γ →ₜ* G} {C X : Set G}

private def TestFunction.toCompactlySupported {Y : Type} [TopologicalSpace Y] :
    TestFunction Y ≃ₗ[ℂ] LocallyConstant.compactlySupported ℂ Y ℂ where
  toFun f := ⟨⟨f.val, isLocallyConstant f⟩,
    LocallyConstant.mem_compactlySupported.2 (hasCompactSupport f)⟩
  invFun f := ⟨f.val, f.val.isLocallyConstant,
    LocallyConstant.mem_compactlySupported.1 f.property, subset_univ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

omit [IsTopologicalGroup Γ] [MeasurableSpace Γ] [BorelSpace Γ] [NonarchimedeanGroup G] [T2Space G]
  [WeaklyLocallyCompactSpace G] in
private lemma IsSlice.toTauCeti (hX : IsSlice j H C X) :
    TauCeti.IsSlice j.toMonoidHom H X C where
  isClosed := hX.isClosed
  mem_iff c := by
    rw [hX.mem_iff]
    refine ⟨fun ⟨g, hg⟩ ↦ ⟨g, _, hg, by show j g * ((j g)⁻¹ * c * j g) * (j g)⁻¹ = c; group⟩,
      fun ⟨γ, y, hy, hc⟩ ↦ ⟨γ, ?_⟩⟩
    rw [← hc]
    simpa [mul_assoc] using hy
  conj_mem_iff γ y hy := by
    simpa [map_inv] using (hX.conj_mem_iff y hy γ⁻¹).trans inv_mem_iff
  eventually_exists_conj y hy U hU :=
    (hX.eventually_exists_conj_mem U hU y hy).mono fun c ⟨o, ho, hox⟩ ↦
      ⟨o, ho, (j o)⁻¹ * c * j o, hox, by show j o * ((j o)⁻¹ * c * j o) * (j o)⁻¹ = c; group⟩

/-- **Descent to a slice.** Let `Γ` have a compact open subgroup `K` and let `μ` and `ν` be Haar
measures on `Γ` and on `H`. Let `X` be a slice of `C` with the fibres of `Γ × X → C` the orbits of
`H`, and let `I` be an invariant distribution on `C`: a linear form on the test functions on `G`
that is invariant under conjugation by `Γ` and depends only on the restriction to `C`. If the
integral of `Ψ (·, y)` over `Γ` vanishes for each `y ∈ X`, then `I f = 0` for every image `f` of
`Ψ`: a test function whose value at `g y g⁻¹`, for `g ∈ Γ` and `y ∈ X`, is the integral of `Ψ` over
the orbit of `(g, y)`. -/
theorem IsInvariantDistribution.eq_zero_of_isImage [T2Space Γ] {K : Subgroup Γ}
    {I : TestFunction G →ₗ[ℂ] ℂ} (hI : IsInvariantDistribution j C I) (hX : IsSlice j H C X)
    (_hK_open : IsOpen (K : Set Γ)) (_hK_compact : IsCompact (K : Set Γ))
    (μ : Measure Γ) [μ.IsHaarMeasure] {ν : Measure H} [ν.IsHaarMeasure]
    {Ψ : TestFunction (Γ × G)} (hΨ : ∀ y ∈ X, ∫ g : Γ, Ψ.val (g, y) ∂μ = 0)
    {f : TestFunction G} (hf : IsImage j ν X Ψ f) : I f = 0 := by
  have hI_conj : ∀ γ (g : LocallyConstant.compactlySupported ℂ G ℂ),
      (I.comp toCompactlySupported.symm.toLinearMap)
        (TauCeti.compactlySupportedRep ℂ (ConjAct G) G ℂ (ConjAct.toConjAct (j γ)) g) =
      (I.comp toCompactlySupported.symm.toLinearMap) g := fun γ g ↦ by
    have h_eq : toCompactlySupported.symm
        (TauCeti.compactlySupportedRep ℂ (ConjAct G) G ℂ (ConjAct.toConjAct (j γ)) g) =
        conjugate j γ (toCompactlySupported.symm g) := by
      ext x
      simp [toCompactlySupported, conjugate_apply, ConjAct.smul_def, mul_assoc]
    simpa [LinearMap.comp_apply, h_eq] using hI.map_conjugate γ (toCompactlySupported.symm g)
  have hI_zero : ∀ g : LocallyConstant.compactlySupported ℂ G ℂ,
      (∀ c ∈ C, (g : LocallyConstant G ℂ) c = 0) →
      (I.comp toCompactlySupported.symm.toLinearMap) g = 0 := fun g hg ↦
    hI.eq_zero (toCompactlySupported.symm g) hg
  exact hX.toTauCeti.map_eq_zero_of_integral_eq_zero_of_eq_fiberIntegral
    j.continuous hX.isClosed_subgroup μ ν (I.comp toCompactlySupported.symm.toLinearMap)
    hI_conj hI_zero (toCompactlySupported Ψ) hΨ (toCompactlySupported f)
    fun γ y hy ↦ by rw [TauCeti.fiberIntegral_apply]; exact hf γ y hy

end Main

end New
