module

import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Topology.Algebra.ClopenNhdofOne
import TauCeti.Algebra.Module.ZMod.Dual
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Selmer.System
public import TauCeti.RingTheory.DiscreteValuationRing.KernelLength
public import New.Congruences.Selmer.AuxiliaryPrimes
import New.Congruences.Selmer.SelmerData

/-!
# The universal twist and one system of equations for all twists

For homomorphisms `h_j : G → ℤ / q` let `ψ_X(g) = ∏ (1 + X_j) ^ (h_j g)`, and let `Sel(x)` be the
Selmer module of the twist of a representation by the value `ψ_x` at a point `x`. The members of all
`Sel(x)` are functions on one finite quotient of the Galois group, and the cocycle rule and the
other conditions are linear equations over `O[X]` for their values.

* `New.Selmer.universalChar`, `New.Selmer.IsTiedPrimes.universalChar_frob`,
  `New.Selmer.IsTiedPrimes.universalChar_tame_gen`: the polynomial `ψ_X` and its values at the
  auxiliary primes.
* `New.Selmer.exists_sharp_polynomial`: delegated to
  `TauCeti.isLeast_length_cocycleSelmerModule_polynomialTwist`.

## Relation to the literature

See `New.Congruences.Selmer.TwistingTheorem` for related work.
-/

@[expose] public section

noncomputable section

namespace New.Selmer

open IsDiscreteValuationRing Module MvPolynomial Matrix.Module

/-- A matrix over `O` acts on `(O / a) ^ n` as its reduction modulo `a` does; `QuotSpan a` is the
ring `O / a`. -/
lemma map_mk_smul {n O : Type} [Fintype n] [DecidableEq n] [CommRing O] {a : O}
    (A : Matrix n n O) (u : n → QuotSpan a) :
    A.map (Ideal.Quotient.mk (Ideal.span {a})) • u = A • u := by
  ext j
  simp [Algebra.smul_def]

section UniversalTwist

open Finset

variable {G σ : Type} {R : Type*} [Monoid G] [CommSemiring R] [Fintype σ] {q : ℕ}
  (h : σ → G →* Multiplicative (ZMod q))

/-- The polynomial `ψ_X(g) = ∏ (1 + X_j) ^ (h_j g)` attached to homomorphisms `h_j : G → ℤ / q`;
for `q ≠ 0` the exponents are taken in the interval `[0, q)`. -/
def universalChar (g : G) : MvPolynomial σ R :=
  ∏ j : σ, (1 + X j) ^ (h j g).toAdd.val

/-- `eval x` sends `universalChar g` to `∏ j, (1 + x j) ^ (h j g).toAdd.val`. -/
lemma eval_universalChar (x : σ → R) (g : G) :
    eval x (universalChar h g) = ∏ j : σ, (1 + x j) ^ (h j g).toAdd.val := by
  simp [universalChar]

/-- At the point `(ζ_j - 1)_j` for `q`-th roots of unity `ζ_j`, the polynomial
`universalChar h g = ∏ (1 + X_j) ^ (h_j g)` takes the value at `g` of the character
`pointChar h ζ hζ = ∏ ζ_j ^ h_j`. -/
lemma aeval_sub_one_universalChar [NeZero q] {A : Type} [CommRing A] [Algebra R A] {ζ : σ → A}
    (hζ : ∀ j : σ, ζ j ^ q = 1) (g : G) :
    aeval (fun j : σ ↦ ζ j - 1) (universalChar (R := R) h g) = pointChar h ζ hζ g := by
  simp [universalChar]

variable {ℓ : ℕ} [ThePrime ℓ] {E ι O : Type} [Field E]
  [EmbeddedNumberField E] [NumberField.IsCMField E] [CommRing O]
  {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)} {N : ℕ} {P₀ : FinPlace E}
  {S₀ J : Finset (FinPlace E)} {d : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)}

open scoped Classical in
private lemma IsTiedPrimes.universalChar_eq_one_add_X (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J d)
    (hN : N ≠ 0) {g : Gal(Ω/E)} (v : J)
    (hg : ∀ w ∈ J, (d w).1.character g = if w = v then Multiplicative.ofAdd 1 else 1) (b : Bool) :
    universalChar (R := R) (fun j : J ↦ (d j).1.character) (idOrConjInv b g) = 1 + X v := by
  have : Fact (1 < ℓ ^ N) := ⟨Nat.one_lt_pow hN (Fact.out : ℓ.Prime).one_lt⟩
  have h_val (w : J) : (d w).1.character (idOrConjInv b g) = (d w).1.character g :=
    (hJ.isAuxPrimeDataAt w w.property).apply_idOrConjInv b g
  rw [universalChar, prod_eq_single_of_mem v (mem_univ v)]
  · simp [h_val, hg v v.property, ZMod.val_one]
  · intro w _ hw
    simp [h_val, hg w w.property, Subtype.coe_ne_coe.2 hw]

/-- Let `ℓ` be prime and `N ≠ 0`. Let `J` be a finite set of primes of the CM field `E` with data
`d` as in `IsTiedPrimes`: each `w ∈ J` carries an anticyclotomic character
`h_w = (d w).1.character` to `ℤ / ℓ ^ N`, and at the Frobenius element `φ = (d v).1.frob` of a prime
`v ∈ J` other than the distinguished prime `P₀ ∈ J`, the character `h_{P₀}` is `1` and the other
`h_w` vanish; `S₀`, `V`, `W` and the slopes play no part. Then at `φ` and at `(c φ c)⁻¹` for the
complex conjugation `c`, the two values of `idOrConjInv b φ`, the polynomial
`ψ_X = ∏ (1 + X_w) ^ h_w` over `R` in variables `X_w`, `w ∈ J`, is `1 + X_{P₀}`. -/
lemma IsTiedPrimes.universalChar_frob (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J d) (hN : N ≠ 0)
    {v : FinPlace E} (hv : v ∈ J) (hv_ne : v ≠ P₀) (b : Bool) :
    universalChar (R := R) (fun j : J ↦ (d j).1.character) (idOrConjInv b (d v).1.frob) =
      1 + X ⟨P₀, hJ.first_mem⟩ :=
  hJ.universalChar_eq_one_add_X hN ⟨P₀, hJ.first_mem⟩ (hJ.char_frob_eq_ite v hv hv_ne) b

/-- Let `ℓ` be prime and `N ≠ 0`. Let `J` be a finite set of primes of the CM field `E` with data
`d` as in `IsTiedPrimes`: each `w ∈ J` carries an anticyclotomic character
`h_w = (d w).1.character` to `ℤ / ℓ ^ N` and a tame generator of inertia; `P₀`, `S₀`, `V`, `W` and
the slopes do not enter the claim. Let `γ = (d v).1.tameGenerator` be the tame generator at a prime
`v` of `J`. At `γ` and at `(c γ c)⁻¹` for the complex conjugation `c`, the two values of
`idOrConjInv b γ`, the polynomial `ψ_X = ∏ (1 + X_w) ^ h_w` over `R` in variables `X_w`, `w ∈ J`,
is `1 + X_v`. -/
lemma IsTiedPrimes.universalChar_tame_gen (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J d) (hN : N ≠ 0)
    (v : J) (b : Bool) :
    universalChar (R := R) (fun j : J ↦ (d j).1.character) (idOrConjInv b (d v).1.tameGenerator) =
      1 + X v :=
  hJ.universalChar_eq_one_add_X hN v (hJ.character_tameGenerator_eq_ite v.property) b

end UniversalTwist

variable {E G n σ O O' : Type} [Field E] [EmbeddedNumberField E] [Monoid G] [Fintype n]
  [DecidableEq n] [Fintype σ] [CommRing O] [CommRing O'] {q : ℕ} {S : Set (FinPlace E)}

/-- The `B = ZMod m` case of `exists_openNormalSubgroup_forall_eq_zero`: there is an open normal
subgroup `G'' ≤ G'` of `Gal(Ω/E)` on which every locally constant function `Gal(Ω/E) → ZMod m` that
is additive on `G'` and vanishes on `inertiaAbove Sᶜ` vanishes. -/
private lemma exists_openNormalSubgroup_forall_zmod_eq_zero (G' : OpenSubgroup Gal(Ω/E)) (m : ℕ)
    [NeZero m] (hS : S.Finite) :
    ∃ G'' : OpenNormalSubgroup Gal(Ω/E),
      G''.toSubgroup ≤ G'.toSubgroup ∧
      ∀ y : Gal(Ω/E) → ZMod m,
        IsLocallyConstant y →
        (∀ g ∈ G', ∀ g' ∈ G', y (g * g') = y g + y g') →
        (∀ g ∈ inertiaAbove Sᶜ, y g = 0) →
        ∀ g ∈ G'', y g = 0 := by
  let : TopologicalSpace (ZMod m) := ⊥
  have : DiscreteTopology (ZMod m) := ⟨rfl⟩
  let H : Subgroup Gal(Ω/E) := G'.toSubgroup
  let V : DiscreteModule ℤ H := .of (.trivial ℤ H (ZMod m))
  let S' : Set (FinPlace (fixedFieldOf H)) := FinPlace.below E ⁻¹' S
  have hS' : S'.Finite := by
    simpa [S'] using
      tendsto_place_comap_cofinite (algebraMap E (fixedFieldOf H)) hS.compl_mem_cofinite
  let Y : Set (H → V) := {y ∈ Z1 V.ρ | ∀ w ∉ S', ∀ A : ClosurePlace, IsPlaceOver A w →
    ∀ g ∈ inertiaGroup H A, y g = 0}
  have hY_fin : Y.Finite := finite_cocycles_unramified_outside V hS'
  have h_nhds : {u : H | ∀ y ∈ Y, y u = y 1} ∈ nhds 1 :=
    hY_fin.eventually_all.2 fun y ⟨⟨hy_cont, _⟩, _⟩ ↦
      ((IsLocallyConstant.iff_continuous y).2 hy_cont).eventually_eq 1
  obtain ⟨W, hW_sub, hW_open, hW_one⟩ :=
    mem_nhds_iff.1 (G'.isOpen.isOpenMap_subtypeVal.image_mem_nhds h_nhds)
  obtain ⟨G'', hG''⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW_open hW_one
  refine ⟨G'', fun g hg ↦ by obtain ⟨u, -, rfl⟩ := hW_sub (hG'' hg); exact u.property,
    fun y hy_const hy_add hy_unr g hg ↦ ?_⟩
  have hy_one : y 1 = 0 := by simpa using hy_add 1 (one_mem G') 1 (one_mem G')
  have h_cocycle : (fun u : H ↦ y u) ∈ Z1 V.ρ := by
    refine ⟨hy_const.continuous.comp continuous_subtypeVal, fun u u' ↦ ?_⟩
    simp [V, hy_add u u.property u' u'.property]
  have h_mem : (fun u : H ↦ y u) ∈ Y := by
    refine ⟨h_cocycle, fun w hw A hA u hu ↦ ?_⟩
    simp [hy_unr u ⟨w.below E, hw, A, hA.isPlaceOver_below, hu⟩]
  obtain ⟨u, hu, rfl⟩ := hW_sub (hG'' hg)
  simpa only [Subgroup.coe_one, hy_one] using hu _ h_mem

/-- There is an open normal subgroup `G'' ≤ G'` of `Gal(Ω/E)` on which every locally constant
function `Gal(Ω/E) → B` into an `m`-torsion abelian group that is additive on `G'` and vanishes on
`inertiaAbove Sᶜ` vanishes. -/
private lemma exists_openNormalSubgroup_forall_eq_zero (G' : OpenSubgroup Gal(Ω/E)) (m : ℕ)
    [NeZero m] (hS : S.Finite) :
    ∃ G'' : OpenNormalSubgroup Gal(Ω/E),
      G''.toSubgroup ≤ G'.toSubgroup ∧
      ∀ (B : Type) [AddCommGroup B], (∀ b : B, m • b = 0) → ∀ z : Gal(Ω/E) → B,
        IsLocallyConstant z →
        (∀ g ∈ G', ∀ g' ∈ G', z (g * g') = z g + z g') →
        (∀ g ∈ inertiaAbove Sᶜ, z g = 0) →
        ∀ g ∈ G'', z g = 0 := by
  obtain ⟨G'', h_le, hG''⟩ := exists_openNormalSubgroup_forall_zmod_eq_zero (S := S) G' m hS
  refine ⟨G'', h_le, fun B _ hm z hz_const hz_add hz_unr g hg ↦ ?_⟩
  by_contra h_ne
  obtain ⟨χ, hχ⟩ := TauCeti.exists_addMonoidHom_zmod_apply_ne_zero hm h_ne
  exact hχ (hG'' (fun x ↦ χ (z x)) (hz_const.comp χ)
    (fun a ha b hb ↦ by rw [hz_add a ha b hb, map_add])
    (fun a ha ↦ by rw [hz_unr a ha, map_zero]) g hg)

/-- The matrices `ψ_x(g) ρ(g)` over `O'`, where `ψ_x(g)` is the value of
`ψ_X(g) = universalChar h g` at the point `x` and `ρ(g)` is mapped by `e`. The function `ψ_x` need
not be multiplicative. -/
def pointTwist (h : σ → G →* Multiplicative (ZMod q)) (x : σ → O') (e : O →+* O')
    (ρ : G → Matrix n n O) (g : G) : Matrix n n O' :=
  eval x (universalChar h g) • (ρ g).map e

/-- The module `Sel(x)`: the locally constant cocycles in `(O' / ℓ ^ M) ^ n` for the twist
`pointTwist h x e ρ` of `ρ` by `ψ_x` that are unramified outside `S` and obey the relations `L`,
with coefficients mapped by `e`. -/
def selmerAtPoint (ℓ M : ℕ) (h : σ → Gal(Ω/E) →* Multiplicative (ZMod q))
    (ρ : Gal(Ω/E) → Matrix n n O) (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n O))
    (e : O →+* O') (x : σ → O') : Submodule O' (Gal(Ω/E) → n → QuotSpan (ℓ ^ M : O')) :=
  selmerModule (pointTwist h x e ρ) S (mapRel e '' L) (QuotSpan (ℓ ^ M : O'))

variable {ℓ M : ℕ} [NeZero ℓ] {h : σ → Gal(Ω/E) →* Multiplicative (ZMod q)}
  {ρ : Gal(Ω/E) →* Matrix n n O}

/-- Let `ℓ ≠ 0`, let the homomorphisms `h j : Gal(Ω/E) → ℤ / q` and the representation `ρ` over `O`,
taken modulo `ℓ ^ M`, be locally constant, let `S` be a finite set of primes of `E` and let `L` be
any set of relations `∑ γ, f γ • c γ = 0` on cocycles `c`. Let `x₀` be a point over a discrete
valuation ring `O₀` of characteristic zero, with `e₀ : O → O₀`. There is a polynomial `P` over `O`
such that the valuation of `P(x₀)` is the length of `Sel(x₀)`, and the valuation of `P(x)` is at
least the length of `Sel(x)` at every point `x` over a ring of the same kind. -/
theorem exists_sharp_polynomial (h_char_const : ∀ j : σ, IsLocallyConstant (h j))
    (hρ : IsLocallyConstant (reduceModPow ℓ M ρ)) (hS : S.Finite)
    (L : Set (Gal(Ω/E) →₀ Matrix n n O)) {O₀ : Type} [CommRing O₀] [DVR O₀] [CharZero O₀]
    (e₀ : O →+* O₀) (x₀ : σ → O₀) :
    ∃ P : MvPolynomial σ O,
      addVal O₀ (eval₂ e₀ x₀ P) = length O₀ (selmerAtPoint ℓ M h ρ S L e₀ x₀) ∧
      ∀ (O' : Type) [CommRing O'] [DVR O'] [CharZero O'] (e : O →+* O') (x : σ → O'),
        length O' (selmerAtPoint ℓ M h ρ S L e x) ≤ addVal O' (eval₂ e x P) := by
  classical
  let G' : OpenSubgroup Gal(Ω/E) := ⟨(⨅ j : σ, (h j).ker) ⊓ (reduceModPow ℓ M ρ).ker, by
    change IsOpen (((⨅ j : σ, (h j).ker : Subgroup Gal(Ω/E)) : Set Gal(Ω/E)) ∩ _)
    rw [Subgroup.coe_iInf]
    exact (isOpen_iInter_of_finite fun j ↦ (h_char_const j).isOpen_fiber 1).inter
      (hρ.isOpen_fiber 1)⟩
  obtain ⟨G'', hG''_le, h_zero⟩ := exists_openNormalSubgroup_forall_eq_zero G' (ℓ ^ M) hS
  let : Fintype (Gal(Ω/E) ⧸ G''.toSubgroup) := .ofFinite _
  let h' : σ → Gal(Ω/E) → ZMod q := fun j g ↦ (h j g).toAdd
  have hh : ∀ j g, ∀ m ∈ G''.toSubgroup, h' j (g * m) = h' j g := fun j g m hm ↦ by
    have hm' : h j m = 1 := (Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 (hG''_le hm)).1) j
    simp [h', map_mul, hm']
  have hρ' : ∀ g, ∀ m ∈ G''.toSubgroup, ∀ p s, (ℓ ^ M : O) ∣ ρ (g * m) p s - ρ g p s := by
    intro g m hm p s
    have hm' : reduceModPow ℓ M ρ m = 1 :=
      MonoidHom.mem_ker.1 (Subgroup.mem_inf.1 (hG''_le hm)).2
    have h_eq : reduceModPow ℓ M ρ (g * m) = reduceModPow ℓ M ρ g := by
      rw [map_mul, hm', mul_one]
    have h_entry := congr_fun₂ h_eq p s
    exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 h_entry)
  have h_sel (O' : Type) [CommRing O'] (e : O →+* O') (x : σ → O') :
      selmerAtPoint ℓ M h ρ S L e x =
        TauCeti.cocycleSelmerModule O' (n → QuotSpan (ℓ ^ M : O'))
          (fun g ↦ (∏ j, (1 + x j) ^ (h' j g).val) • (ρ g).map e)
          (inertiaAbove Sᶜ ∪ G''.toSubgroup)
          (Finsupp.mapRange e.mapMatrix (map_zero _) '' L) := by
    ext z
    rw [selmerAtPoint, mem_selmerModule_iff, TauCeti.mem_cocycleSelmerModule_iff]
    have h_pt (g : Gal(Ω/E)) :
        pointTwist h x e ρ g = (∏ j, (1 + x j) ^ (h' j g).val) • (ρ g).map e := by
      simp [pointTwist, eval_universalChar, h']
    simp only [h_pt, Set.mem_union, mem_obeying]
    refine ⟨fun ⟨hcoc, hunr, hrel, hconst⟩ ↦ ⟨hconst, hcoc, fun g hg ↦ ?_, hrel⟩,
      fun ⟨hconst, hcoc, hunr, hrel⟩ ↦ ⟨hcoc, fun g hg ↦ hunr g (.inl hg), hrel, hconst⟩⟩
    rcases hg with hg | hg
    · exact hunr g hg
    · have h_add : ∀ u ∈ G', ∀ u' ∈ G', z (u * u') = z u + z u' := fun u hu u' _ ↦ by
        obtain ⟨hu_char, hu_red⟩ := Subgroup.mem_inf.1 hu
        have hu_c (j : σ) : h j u = 1 := MonoidHom.mem_ker.1 (Subgroup.mem_iInf.1 hu_char j)
        have h1 : (∏ j, (1 + x j) ^ (h' j u).val) = 1 := by simp [h', hu_c]
        let ē : QuotSpan (ℓ ^ M : O) →+* QuotSpan (ℓ ^ M : O') :=
          Ideal.quotientMap _ e (by simp)
        have h_red : ((ρ u).map e).map (Ideal.Quotient.mk (.span {(ℓ ^ M : O')})) =
            (reduceModPow ℓ M ρ u).map ē := by
          ext i j; simp [ē, reduceModPow]
        rw [hcoc u u', h1, one_smul, ← map_mk_smul, h_red, MonoidHom.mem_ker.1 hu_red,
          Matrix.map_one ē ē.map_zero ē.map_one, one_smul]
      exact h_zero (n → QuotSpan (ℓ ^ M : O'))
        (fun b ↦ funext fun i ↦ nsmul_quot_eq_zero dvd_rfl (b i)) z hconst h_add hunr g hg
  have h_least (O' : Type) [CommRing O'] [DVR O'] [CharZero O'] (e : O →+* O') (x : σ → O') :
      IsLeast ((fun P ↦ addVal O' (eval₂ e x P)) ''
          (TauCeti.cocycleSelmerMatrix G''.toSubgroup (TauCeti.polynomialTwistMatrix (⇑ρ) h')
            (inertiaAbove Sᶜ)
            (Finsupp.mapRange MvPolynomial.C.mapMatrix (map_zero _) '' L)).rowLatticeMinors
            (MvPolynomial.C (ℓ ^ M : O)))
        (length O' (selmerAtPoint ℓ M h ρ S L e x)) := by
    have h_raw := TauCeti.isLeast_length_cocycleSelmerModule_polynomialTwist
      (N := G''.toSubgroup) (ρ := ⇑ρ) (h := h') (a := (ℓ ^ M : O)) (X := inertiaAbove Sᶜ) (L := L)
      G''.isOpen hh hρ' e x (by simp [NeZero.ne])
    rw [h_sel O' e x]
    generalize ha : e (ℓ ^ M : O) = a at h_raw
    have ha' : a = (ℓ ^ M : O') := by rw [← ha]; simp
    subst ha'
    exact h_raw
  obtain ⟨P, hP, h_sharp⟩ := (h_least O₀ e₀ x₀).1
  exact ⟨P, h_sharp, fun O' _ _ _ e x ↦ (h_least O' e x).2 (Set.mem_image_of_mem _ hP)⟩

end New.Selmer

end
