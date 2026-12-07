module

import TauCeti.RingTheory.MvPolynomial.GaussFiltration
import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Root.Lemma
public import Mathlib.LinearAlgebra.Matrix.Swap
public import New.UpperBound.ElementaryDivisors.TwistingData

/-!
# Gauss filtrations, Stepanov's count and the root lemma

Adapter delegating the Gauss filtration and root lemma to
`TauCeti.RingTheory.MvPolynomial.GaussFiltration` and
`TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Root.Lemma`.
-/

@[expose] public section

namespace New

/-! ### Filtrations and Gauss weights -/

/-- A decreasing multiplicative filtration of a commutative ring by additive subgroups F_t, t
real: 1 ∈ F_0, F_s·F_t ⊆ F_{s+t}, and F_t ⊆ F_s for s ≤ t. -/
class IsRealFiltration {R : Type} [CommRing R] (F : ℝ → AddSubgroup R) extends
    SetLike.GradedMonoid F where
  /-- The filtration is decreasing: `F t ≤ F s` for `s ≤ t`. -/
  antitone : Antitone F

open MvPolynomial Matrix Finsupp SetLike Nat Ideal.Quotient IsRealFiltration AddSubgroup

section Filtration

variable {σ : Type*} {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

/-- For a ring element `w` and real `t`, the additive subgroup of elements divisible by `w` to the
power `max(⌈t⌉, 0)`. -/
@[simp] def adicFiltration (w : R) (t : ℝ) : AddSubgroup R where
  carrier := {x : R | w ^ ⌈t⌉₊ ∣ x}
  add_mem' := Dvd.dvd.add
  zero_mem' := by simp only [Set.mem_ofPred_eq, dvd_zero]
  neg_mem' := by simp only [Set.mem_ofPred_eq, dvd_neg, imp_self, implies_true]

/-- Membership in the adic filtration: `x ∈ adicFiltration w t` if and only if `w ^ ⌈t⌉₊ ∣ x`. -/
lemma mem_adicFiltration_iff {w : R} {t : ℝ} {x : R} : x ∈ adicFiltration w t ↔ w ^ ⌈t⌉₊ ∣ x :=
  Iff.rfl

private lemma adicFiltration_eq (w : R) : adicFiltration w = TauCeti.adicFiltration w :=
  funext fun _ ↦ AddSubgroup.ext fun _ ↦ TauCeti.mem_adicFiltration_iff.symm

instance (w : R) : IsRealFiltration (adicFiltration w) where
  toGradedMonoid := (adicFiltration_eq w).symm ▸ TauCeti.adicFiltration.gradedMonoid w
  antitone := (adicFiltration_eq w).symm ▸ TauCeti.antitone_adicFiltration w

/-- The Gauss filtration: for subgroups `F t` of `R` and weights `c` of the variables, the additive
group of polynomials whose coefficient at each `x ^ α` lies in `F (t - c · α)`. -/
def gaussFiltration (F : ℝ → AddSubgroup R) (c : σ → ℝ) (t : ℝ) :
    AddSubgroup (MvPolynomial σ R) where
  carrier := {f : MvPolynomial σ R | ∀ α : σ →₀ ℕ, f.coeff α ∈ F (t - weight c α)}
  add_mem' hf hg α := by
    simpa only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply] using
      add_mem (hf α) (hg α)
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
      Pi.zero_apply, zero_mem, implies_true]
  neg_mem' := by
    simp only [Set.mem_ofPred_eq, AddMonoidAlgebra.coeff_neg, Finsupp.coe_neg,
      Pi.neg_apply, neg_mem_iff, imp_self, implies_true]

private lemma gaussFiltration_eq (F : ℝ → AddSubgroup R) (c : σ → ℝ) :
    gaussFiltration F c = TauCeti.gaussFiltration F c :=
  funext fun _ ↦ AddSubgroup.ext fun _ ↦ TauCeti.mem_gaussFiltration_iff.symm

variable {F : ℝ → AddSubgroup R} {c : σ → ℝ} {w : R} {t : ℝ}

/-- Membership criterion for the Gauss filtration on multivariate polynomials. -/
lemma mem_gaussFiltration_iff {f : MvPolynomial σ R} :
    f ∈ gaussFiltration F c t ↔ ∀ α : σ →₀ ℕ, f.coeff α ∈ F (t - weight c α) := Iff.rfl

/-- If `t ≤ 0` whenever `x ≠ 0`, then `x ∈ adicFiltration w t`. -/
lemma mem_adicFiltration_of_nonpos {x : R} (h_nonpos : x ≠ 0 → t ≤ 0) :
    x ∈ adicFiltration w t := by
  rw [adicFiltration_eq]
  exact TauCeti.mem_adicFiltration_of_nonpos h_nonpos

/-- The term `x * X ^ α` lies in the level `t` of the Gauss filtration if `x` lies in
`F (t - c · α)`. -/
lemma monomial_mem_gaussFiltration {α : σ →₀ ℕ} {x : R} (hx : x ∈ F (t - weight c α)) :
    monomial α x ∈ gaussFiltration F c t := by
  rw [gaussFiltration_eq]
  exact TauCeti.monomial_mem_gaussFiltration hx

/-- If `x ∈ F t`, then `C x ∈ gaussFiltration F c t`. -/
lemma C_mem_gaussFiltration {x : R} (hx : x ∈ F t) :
    (C x : MvPolynomial σ R) ∈ gaussFiltration F c t := by
  rw [gaussFiltration_eq]
  exact TauCeti.C_mem_gaussFiltration hx

instance {σ R : Type} [CommRing R] {F : ℝ → AddSubgroup R} {c : σ → ℝ} [IsRealFiltration F] :
    IsRealFiltration (gaussFiltration F c) where
  toGradedMonoid := (gaussFiltration_eq F c).symm ▸ TauCeti.gaussFiltration.gradedMonoid
  antitone := (gaussFiltration_eq F c).symm ▸
    TauCeti.antitone_gaussFiltration IsRealFiltration.antitone

/-- Substitution preserves any nonnegative gain `δ`. -/
lemma algHom_sub_mem_gaussFiltration_of_gain {δ : ℝ} (hδ : 0 ≤ δ)
    (χ : MvPolynomial σ R →ₐ[R] A) (G : ℝ → AddSubgroup A)
    [IsRealFiltration G] {f : MvPolynomial σ R} (hf : f ∈ gaussFiltration F c t)
    (hχ : ∀ i : σ, χ (X i) ∈ G (c i)) (ψ : MvPolynomial σ R →ₐ[R] A)
    (hψ : ∀ i : σ, ψ (X i) - χ (X i) ∈ G (c i + δ))
    (hF : ∀ {s : ℝ} {x : R}, x ∈ F s → algebraMap R A x ∈ G s) :
    ψ f ∈ G t ∧ ψ f - χ f ∈ G (t + δ) :=
  TauCeti.algHom_sub_mem_of_mem_gaussFiltration χ G IsRealFiltration.antitone
    (TauCeti.mem_gaussFiltration_iff.mpr (mem_gaussFiltration_iff.mp hf)) hχ ψ hδ hψ hF

/-- The `1 / 20` gain for the substitutions used at the root and at its finite translates. -/
lemma algHom_sub_mem_of_mem_gaussFiltration (χ : MvPolynomial σ R →ₐ[R] A) (G : ℝ → AddSubgroup A)
    [IsRealFiltration G] {f : MvPolynomial σ R} (hf : f ∈ gaussFiltration F c t)
    (hχ : ∀ i : σ, χ (X i) ∈ G (c i)) (ψ : MvPolynomial σ R →ₐ[R] A)
    (hψ : ∀ i : σ, ψ (X i) - χ (X i) ∈ G (c i + 20⁻¹))
    (hF : ∀ {s : ℝ} {x : R}, x ∈ F s → algebraMap R A x ∈ G s) :
    ψ f ∈ G t ∧ ψ f - χ f ∈ G (t + 20⁻¹) :=
  algHom_sub_mem_gaussFiltration_of_gain (by norm_num) χ G hf hχ ψ hψ hF

end Filtration

/-! ### One root and one letter -/

section Root

variable {R : Type} {N k : ℕ} {W : Type} [CommRing R] [CommRing W] [IsLocalRing W]
  {a a' : Fin k}

/-- The group `SL₂(W)` placed in the rows and columns `a`, `a'` of `GL_k(W)`: the matrices of
determinant `1` that agree with the identity matrix at `(i, j)` unless both `i` and `j` are among
`a`, `a'`. It is trivial for `a = a'`. -/
def rootSL (W : Type) [CommRing W] (a a' : Fin k) : Subgroup (GL (Fin k) W) :=
  agreeWithOneOn (fun i j : Fin k ↦ (i ≠ a ∧ i ≠ a') ∨ (j ≠ a ∧ j ≠ a')) W
    (fun _ _ _ hij ↦ hij.imp .inl .inr) ⊓ GeneralLinearGroup.det.ker

omit [IsLocalRing W] in
/-- Under `τ a = τ a'`, the subgroup `rootSL W a a'` lies in the Levi subgroup `levi W τ`. -/
lemma rootSL_le_levi {τ : Fin k → ℕ} (hτ : τ a = τ a') : rootSL W a a' ≤ levi W τ :=
  fun _ hg i j hij ↦ (hg.1 i j <| by
    by_cases hi : i = a ∨ i = a'
    · refine .inr ⟨fun h ↦ hij ?_, fun h ↦ hij ?_⟩ <;>
        rcases hi with rfl | rfl <;> subst h <;> first | rfl | exact hτ | exact hτ.symm
    · exact .inl (not_or.1 hi)).trans (one_apply_ne (ne_of_apply_ne τ hij))

private lemma rootSL_eq (W : Type) [CommRing W] (a a' : Fin k) :
    rootSL W a a' = TauCeti.rootSL W a a' := by
  ext g
  rw [TauCeti.mem_rootSL_iff]
  simp only [rootSL, Subgroup.mem_inf, mem_agreeWithOneOn, MonoidHom.mem_ker, Units.ext_iff,
    GeneralLinearGroup.val_det_apply, Units.val_one]

private def FrobeniusCycle.toTauCeti (T : FrobeniusCycle N W R) :
    TauCeti.FrobeniusCycle W R N where
  p := T.p
  prime := T.prime
  e := T.frobExp
  five_le_pow := T.five_le_P
  ι := T.embedding
  isEven := T.isEven
  isEven_add_one := T.isEven_succ
  w := T.sqrtPrime
  w_sq := T.sqrtPrime_sq
  card_residueField := T.card_residueField
  dvd_ι_add_one_sub_pow := T.frobenius_congr

private lemma FrobeniusCycle.toTauCeti_polyAction [NeZero N] (T : FrobeniusCycle N W R)
    (g : GL (Fin k) W) : T.polyAction g = T.toTauCeti.twistedAction g := by
  refine MvPolynomial.algHom_ext fun ⟨c, s⟩ ↦ ?_
  rw [polyAction_X, TauCeti.FrobeniusCycle.twistedAction_X_eq_sum_C_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  cases h : T.isEven s <;>
    simp [toTauCeti, letterMatrix_apply, h, GeneralLinearGroup.coe_inverseTranspose]

private lemma FrobeniusCycle.toTauCeti_posIndex (T : FrobeniusCycle N W R) (a a' : Fin k)
    (s : ZMod N) : T.rootVar a a' s = (T.toTauCeti.posIndex a a' s, s) := by
  cases h : T.isEven s <;> simp [rootVar, toTauCeti, h]

private lemma FrobeniusCycle.toTauCeti_negIndex (T : FrobeniusCycle N W R) (a a' : Fin k)
    (s : ZMod N) : T.rootVar a' a s = (T.toTauCeti.negIndex a a' s, s) := by
  cases h : T.isEven s <;> simp [rootVar, toTauCeti, h]

private lemma FrobeniusCycle.toTauCeti_defectWeight [NeZero N] (T : FrobeniusCycle N W R)
    {a a' : Fin k} (ha : a ≠ a') (i : ZMod N) :
    T.defectWeight i a a' = T.toTauCeti.defectWeight a a' i := by
  funext ⟨b, s⟩
  have hne : T.toTauCeti.negIndex a a' s ≠ T.toTauCeti.posIndex a a' s :=
    mt T.toTauCeti.negIndex_eq_posIndex_iff.mp ha
  have hP : T.toTauCeti.P = T.P := T.toTauCeti.P_def
  have hq : T.toTauCeti.q = T.q := T.toTauCeti.q_def.trans (by rw [hP])
  rw [TauCeti.FrobeniusCycle.defectWeight_def, defectWeight,
    T.toTauCeti_posIndex a a' s, T.toTauCeti_negIndex a a' s, hP, hq]
  by_cases hb1 : b = T.toTauCeti.posIndex a a' s
  · subst hb1; simp [hne.symm]
  · by_cases hb2 : b = T.toTauCeti.negIndex a a' s
    · subst hb2; simp [ha, neg_div]
    · simp [hb1, hb2]

end Root

variable {R : Type} {N k : ℕ} {W : Type} [CommRing R] [NeZero N] [CommRing W] [IsLocalRing W]

/-- The root lemma, delegated to `TauCeti.FrobeniusCycle.defect_nonpos_of_extreme_term`. -/
theorem FrobeniusCycle.defect_nonpos_of_extreme_term (T : FrobeniusCycle N W R) {a a' : Fin k}
    (i : ZMod N) {c : Fin k × ZMod N → ℝ}
    (hc : ∀ s : ZMod N, c (T.rootVar a a' s) - c (T.rootVar a' a s) ∈ Set.Icc 2⁻¹ 1)
    {f : MvPolynomial (Fin k × ZMod N) R} {α : Fin k × ZMod N →₀ ℕ} {l : ℕ}
    (h_least : ∀ g ∈ rootSL W a a',
      T.polyAction g f ∈ gaussFiltration (adicFiltration T.sqrtPrime) c (l + weight c α))
    (h_not_dvd : ¬T.sqrtPrime ^ (l + 1) ∣ f.coeff α) : weight (T.defectWeight i a a') α ≤ 0 := by
  have ha : a ≠ a' := by
    rintro rfl
    have h_lower := (hc i).1
    norm_num at h_lower
  rw [T.toTauCeti_defectWeight ha i, ← T.toTauCeti.coe_defect a a' i]
  refine T.toTauCeti.defect_nonpos_of_extreme_term i
    (fun s ↦ by
      have h := hc s
      rwa [T.toTauCeti_posIndex a a' s, T.toTauCeti_negIndex a a' s] at h)
    (fun g hg ↦ ?_) h_not_dvd
  rw [← T.toTauCeti_polyAction g, ← gaussFiltration_eq, ← adicFiltration_eq]
  exact h_least g (by rwa [rootSL_eq])

/-! ### Consequences -/

/-- The translate of a polynomial `f` by `g` in `GL_k(W)` has total degree at most that of `f`. -/
lemma FrobeniusCycle.totalDegree_polyAction_le (T : FrobeniusCycle N W R) (g : GL (Fin k) W)
    (f : MvPolynomial (Fin k × ZMod N) R) : (T.polyAction g f).totalDegree ≤ f.totalDegree := by
  rw [T.toTauCeti_polyAction g]
  exact T.toTauCeti.totalDegree_twistedAction_le g f

/-- For the variable weights `fun x ↦ depth x - T.defectWeight i a a' x / 3`, the weight of `α` is
`weight depth α` minus a third of `weight (T.defectWeight i a a') α`. -/
lemma FrobeniusCycle.weight_sub_defectWeight_div_three (T : FrobeniusCycle N W R) {a a' : Fin k}
    (i : ZMod N) (depth : Fin k × ZMod N → ℝ) (α : Fin k × ZMod N →₀ ℕ) :
    weight (fun x : Fin k × ZMod N ↦ depth x - T.defectWeight i a a' x / 3) α =
      weight depth α - weight (T.defectWeight i a a') α / 3 := by
  simp only [weight_eq_sum, nsmul_eq_mul, mul_sub, mul_div, Finset.sum_sub_distrib,
    ← Finset.sum_div]

/-- A large defect forces a divisible coefficient, delegated to
`TauCeti.FrobeniusCycle.mem_gaussFiltration_sub_defect_div_three`. -/
theorem FrobeniusCycle.mem_gaussFiltration_sub_defect_div_three (T : FrobeniusCycle N W R)
    {a a' : Fin k} (i : ZMod N) {depth : Fin k × ZMod N → ℝ}
    (h_step : ∀ s : ZMod N, depth (T.rootVar a a' s) - depth (T.rootVar a' a s) = 1)
    {v₀ : ℝ} {f : MvPolynomial (Fin k × ZMod N) R}
    (hf : ∀ g ∈ rootSL W a a', T.polyAction g f ∈ gaussFiltration (adicFiltration T.sqrtPrime) depth
      v₀) :
    f ∈ gaussFiltration (adicFiltration T.sqrtPrime)
      (fun x : Fin k × ZMod N ↦ depth x - T.defectWeight i a a' x / 3) v₀ := by
  have ha : a ≠ a' := by
    rintro rfl
    linarith [h_step i]
  rw [gaussFiltration_eq, adicFiltration_eq, T.toTauCeti_defectWeight ha i]
  refine T.toTauCeti.mem_gaussFiltration_sub_defect_div_three i
    (fun s ↦ by
      have h := h_step s
      rwa [T.toTauCeti_posIndex a a' s, T.toTauCeti_negIndex a a' s] at h)
    fun g hg ↦ ?_
  rw [← T.toTauCeti_polyAction g, ← gaussFiltration_eq, ← adicFiltration_eq]
  exact hf g (by rwa [rootSL_eq])

/-- The root lemma for weights that rise by `1`, over a field of characteristic `T.p`, delegated to
`TauCeti.FrobeniusCycle.defect_nonpos_of_least`. -/
lemma FrobeniusCycle.weight_defectWeight_nonpos_of_least {a a' : Fin k} {K : Type} [Field K]
    (T : FrobeniusCycle N W K) [CharP K T.p] (i : ZMod N)
    {height : Fin k × ZMod N → ℝ}
    (h_step : ∀ s : ZMod N, height (T.rootVar a a' s) - height (T.rootVar a' a s) = 1)
    {f : MvPolynomial (Fin k × ZMod N) K} {α : Fin k × ZMod N →₀ ℕ}
    (h_least : ∀ g ∈ rootSL W a a',
      T.polyAction g f ∈ gaussFiltration (adicFiltration T.sqrtPrime) height (weight height α))
    (hα : f.coeff α ≠ 0) : weight (T.defectWeight i a a') α ≤ 0 := by
  have ha : a ≠ a' := by
    rintro rfl
    linarith [h_step i]
  have w_zero : T.sqrtPrime = 0 := (pow_eq_zero_iff two_ne_zero).1
    (T.sqrtPrime_sq.trans (CharP.cast_eq_zero K _))
  rw [T.toTauCeti_defectWeight ha i, ← T.toTauCeti.coe_defect a a' i]
  refine T.toTauCeti.defect_nonpos_of_least i
    (fun s ↦ by
      have h := h_step s
      rwa [T.toTauCeti_posIndex a a' s, T.toTauCeti_negIndex a a' s] at h)
    (fun g hg β hβ ↦ ?_) hα
  have hmem := (h_least g (by rwa [rootSL_eq]) β)
  rw [mem_adicFiltration_iff, T.toTauCeti_polyAction g] at hmem
  by_contra hlt
  push Not at hlt
  have hpos : 0 < ⌈weight height α - weight height β⌉₊ := Nat.ceil_pos.mpr (sub_pos.mpr hlt)
  rw [w_zero, zero_pow hpos.ne', zero_dvd_iff] at hmem
  exact hβ hmem

end New
