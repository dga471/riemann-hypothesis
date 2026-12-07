module

public import Mathlib.GroupTheory.Transfer
import Mathlib.Algebra.GroupWithZero.Action.Regular
import Lib.General.Groups.ProfiniteCharacters
public import Lib.Weil.Unramified.HeckeGL
public import Lib.LocalGL.Iwahori.ParahoricStructure
public import TauCeti.RepresentationTheory.NormDeformation.Basic
public import TauCeti.RepresentationTheory.NormDeformation.Logarithm
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.LineHyperplane.Transfer

/-!
# Norms, logarithms and first-order deformations of the norm (TauCeti adapter)

Delegates the norm-deformation, logarithm, coset-derivative, and finite-field line-stabiliser
transfer API to `TauCeti.RepresentationTheory.NormDeformation.{Basic, Logarithm}` and
`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.LineHyperplane.Transfer`.
-/

@[expose] public section

/-!
## Congruences, norms and the family
-/

section NormsAndFamily

open Finset ZMod

namespace New.Patching

universe u

section Congruence

variable {R S : Type*} [Ring R] [Ring S] {σ : R →+* S} {m k : ℕ}

/-- A ring map `σ` is a reduction modulo `m / k` if it kills every `x` with `k x ∈ m R`. -/
abbrev IsReductionMod (σ : R →+* S) (m k : ℕ) : Prop :=
  TauCeti.IsReductionMod σ m k

/-- If `σ` is a reduction modulo `m / k` (`IsReductionMod σ m k`), then `σ` kills `m`:
`(m : S) = 0`. -/
lemma IsReductionMod.natCast_eq_zero (hσ : IsReductionMod σ m k) : (m : S) = 0 :=
  TauCeti.IsReductionMod.natCast_eq_zero hσ

/-- Let `R` be an `O`-algebra that has no `k`-torsion, and let `μ ∈ O` satisfy `k μ = m`. There is a
ring map `σ` on `R` that is a reduction modulo `m / k` (it kills `x` if `k x ∈ m R`) and whose
kernel lies in `μ R`. -/
lemma exists_isReductionMod {O : Type*} {R : Type u} [CommRing O] [Ring R] [Algebra O R] {μ : O}
    (hμ : (k : O) * μ = (m : O)) (hk : IsSMulRegular R k) :
    ∃ (S : Type u) (_ : Ring S) (σ : R →+* S),
      IsReductionMod σ m k ∧ ∀ a b : R, σ a = σ b → ∃ y : R, a - b = μ • y :=
  TauCeti.exists_isReductionMod hμ hk

end Congruence

section Norms

variable {Γ R : Type*} [Group Γ] [Fintype Γ] [Ring R] (ρ : Γ →* R)

/-- The norm `∑ ρ h` is fixed by left multiplication with `ρ g`. -/
lemma mul_sum_monoidHom (g : Γ) : ρ g * ∑ h : Γ, ρ h = ∑ h : Γ, ρ h :=
  TauCeti.mul_sum_monoidHom ρ g

/-- The norm `∑ ρ h` is fixed by right multiplication with `ρ g`. -/
lemma sum_monoidHom_mul (g : Γ) : (∑ h : Γ, ρ h) * ρ g = ∑ h : Γ, ρ h :=
  TauCeti.sum_monoidHom_mul ρ g

end Norms

section Family

variable {J R : Type*} [Fintype J] [DecidableEq J] [Ring R]
  {Γ : J → Type*} [∀ j : J, Group (Γ j)] [∀ j : J, Fintype (Γ j)]

/-- Let `ρ` map a product of finite groups `Γ j` into pairwise commuting subrings `𝒜 j` of a ring
`R`, and let `der j ∈ 𝒜 j`. Then the coefficients `N S` of `∏ (Nm j + α j * der j)` commute with
every element that commutes with all `𝒜 j`, have `N ∅ = ∑ ρ g`, and for `j ∉ S` factor as
`N S = N' * Nm j` and `N (insert j S) = N' * der j` with the same `N'`. -/
lemma exists_empty_eq_sum_and_insert_eq_mul (ρ : (∀ j : J, Γ j) →* R) (𝒜 : J → Subring R)
    (h𝒜 : ∀ i j : J, i ≠ j → ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, Commute a b)
    (hρ : ∀ (j : J) (g : Γ j), ρ (Pi.mulSingle j g) ∈ 𝒜 j)
    {der : J → R} (h_der : ∀ j : J, der j ∈ 𝒜 j) :
    ∃ N : Finset J → R,
      (∀ t : R, (∀ j : J, ∀ a ∈ 𝒜 j, Commute t a) → ∀ S : Finset J, Commute t (N S)) ∧
      N ∅ = ∑ g : (j : J) → Γ j, ρ g ∧
      ∀ (j : J) (S : Finset J), j ∉ S → ∃ N' : R,
        N S = N' * ∑ g : Γ j, ρ (Pi.mulSingle j g) ∧ N (insert j S) = N' * der j :=
  TauCeti.exists_empty_eq_sum_and_insert_eq_mul ρ 𝒜 h𝒜 hρ h_der

end Family

section TopCoefficient

open MvPolynomial

variable {J R R' : Type*} [Fintype J] [DecidableEq J] [Ring R] [Ring R'] {σ : R →+* R'}

/-- Let `σ : R → R'` be a ring map, write `a ≡ b` for `σ a = σ b` and `∂ j = der j`, and let the
commutative ring `T` map to `R` by `ac`. If `Nm j * ac t = 0` and `∂ j * ac t ≡ Nm j * ac r`, then
the top coefficient of `𝒩 · G (t - X j r)` is `≡ 0`. -/
lemma map_top_coeff_mul_C_sub_X_mul_C_eq_zero {N : Finset J → R} {der : J → R} {T : Type*}
    [CommRing T] (ac : T →+* R) {Nm : J → R}
    (h_factor : ∀ (j : J) (S : Finset J), j ∉ S →
      ∃ N' : R, N S = N' * Nm j ∧ N (insert j S) = N' * der j)
    {j : J} {t r : T} (h_norm : Nm j * ac t = 0) (h_tie : σ (der j * ac t) = σ (Nm j * ac r))
    (G : MvPolynomial J T) :
    σ (∑ S : Finset J,
      N Sᶜ * ac ((G * (C t - X j * C r)).coeff (∑ i ∈ S, .single i 1))) = 0 :=
  TauCeti.map_top_coeff_mul_C_sub_X_mul_C_eq_zero ac h_factor h_norm h_tie G

end TopCoefficient

section Factorisation

variable {J R R' : Type*} [Fintype J] [DecidableEq J] [Ring R] [Ring R'] {σ : R →+* R'}
  {Γ : J → Type*} [∀ j : J, Group (Γ j)] [∀ j : J, Fintype (Γ j)]

/-- Let `ρ` map the product of the finite groups `Γ j` to the ring `R`, and let `σ : R → R'` be a
ring map. Then for `i ≥ #S` there is a `Y` with `(n^2 δ') ^ i N S ≡ Y Nm`, and `Y = (n^2 δ') ^ i`
if `S` is empty. -/
lemma exists_map_pow_mul_family_eq_mul_norm {ρ : (∀ j : J, Γ j) →* R} {N : Finset J → R}
    {der : J → R} {Ψ δ' : R} {n : ℕ} (hΨ : ∑ g : (j : J) → Γ j, ρ g⁻¹ * Ψ * ρ g = n)
    (hδ'ρ : ∀ g : (j : J) → Γ j, Commute δ' (ρ g)) (hδ'N : ∀ S : Finset J, Commute δ' (N S))
    (h_empty : N ∅ = ∑ g : (j : J) → Γ j, ρ g)
    (h_factor : ∀ (j : J) (S : Finset J), j ∉ S → ∃ N' : R,
      N S = N' * ∑ g : Γ j, ρ (Pi.mulSingle j g) ∧ N (insert j S) = N' * der j)
    (h_der : ∀ (j : J) (g : Γ j), ∃ Z : R,
      σ (n • (der j * (ρ (Pi.mulSingle j g) - 1))) = σ ((∑ k : Γ j, ρ (Pi.mulSingle j k)) * Z) ∧
        δ' * (∑ k : (j : J) → Γ j, ρ k) * Z = 0)
    (S : Finset J) {i : ℕ} (hi : #S ≤ i) :
    ∃ Y : R,
      σ ((n ^ 2 • δ') ^ i * N S) = σ (Y * ∑ g : (j : J) → Γ j, ρ g) ∧
      (S = ∅ → Y = (n ^ 2 • δ') ^ i) :=
  TauCeti.exists_map_pow_mul_family_eq_mul_norm hΨ hδ'ρ hδ'N h_empty h_factor h_der S hi

end Factorisation

end New.Patching

end NormsAndFamily

/-!
## The first entry on the stabiliser of a line
-/

section LineStabiliserLog

open Valued Finset IsLocalRing Matrix GeneralLinearGroup

namespace New.Patching

section FiniteField

variable (F : Type) [Field F] (N : ℕ) [NeZero N]

/-- The stabiliser in `GL_N(F)` of the line of the first basis vector. -/
def residueLineStabilizer : Subgroup (GL (Fin N) F) := parabolic fun i : Fin N ↦ min 1 i.val

variable {F N}

lemma mem_residueLineStabilizer {g : GL (Fin N) F} :
    g ∈ residueLineStabilizer F N ↔ ∀ i ≠ 0, g i 0 = 0 := by
  change (∀ i j : Fin N, min 1 j.val < min 1 i.val → g i j = 0) ↔ ∀ i ≠ 0, g i 0 = 0
  refine ⟨fun hg i hi ↦ hg i 0 (by grind), fun hg i j hij ↦ ?_⟩
  obtain ⟨rfl, hi⟩ : j = 0 ∧ i ≠ 0 := by grind
  exact hg i hi

lemma mul_apply_zero_of_mem_residueLineStabilizer (h : GL (Fin N) F) {p : GL (Fin N) F}
    (hp : p ∈ residueLineStabilizer F N) (i : Fin N) : (h * p) i 0 = h i 0 * p 0 0 :=
  calc (h * p) i 0 = ∑ j : Fin N, h i j * p j 0 := Matrix.mul_apply
    _ = h i 0 * p 0 0 := Fintype.sum_eq_single 0 fun j hj ↦ by
        rw [mem_residueLineStabilizer.1 hp j hj, mul_zero]

/-- The first entry `g ↦ g 0 0`, a character of the stabiliser of the line of the first basis
vector: the scalar by which `g` acts on that line. -/
noncomputable def firstEntry : residueLineStabilizer F N →* Fˣ :=
  MonoidHom.toHomUnits
    { toFun g := (g : GL (Fin N) F) 0 0
      map_one' := by simp
      map_mul' g h := mul_apply_zero_of_mem_residueLineStabilizer (g : GL (Fin N) F) h.property 0 }

variable [Finite F]

private lemma transfer_eq_of_eq {G A : Type*} [Group G] [CommGroup A]
    {H₁ H₂ : Subgroup G} [H₁.FiniteIndex] [H₂.FiniteIndex] (h : H₁ = H₂)
    (f₁ : H₁ →* A) (f₂ : H₂ →* A) (hf : ∀ x (hx : x ∈ H₁), f₁ ⟨x, hx⟩ = f₂ ⟨x, h ▸ hx⟩) :
    f₁.transfer = f₂.transfer := by
  subst h
  congr 1
  ext ⟨x, hx⟩
  exact hf x hx

private lemma transfer_firstEntry (g : GL (Fin N) F) :
    (firstEntry (F := F) (N := N)).transfer g = GeneralLinearGroup.det g := by
  have hH : residueLineStabilizer F N = TauCeti.lineStabilizer F (0 : Fin N) := by
    ext x
    simp [mem_residueLineStabilizer, TauCeti.mem_lineStabilizer_iff]
  have h_eq : (firstEntry (F := F) (N := N)).transfer =
      (TauCeti.lineStabilizerChar F (0 : Fin N)).transfer :=
    transfer_eq_of_eq hH (firstEntry (F := F) (N := N)) (TauCeti.lineStabilizerChar F (0 : Fin N))
      fun x hx ↦ by ext; simp [firstEntry, TauCeti.coe_lineStabilizerChar_apply]
  rw [h_eq, TauCeti.transfer_lineStabilizerChar]

/-- Let `F` be a finite field, `l` a homomorphism from `Fˣ` to a commutative group, and `firstEntry`
the character `g ↦ g 0 0` of the stabiliser in `GL_N(F)` of the line of the first basis vector. The
transfer of `l ∘ firstEntry` to `GL_N(F)` is `l ∘ det`. -/
lemma transfer_comp_firstEntry {A : Type*} [CommGroup A] (l : Fˣ →* A) :
    (l.comp (firstEntry (N := N))).transfer = l.comp GeneralLinearGroup.det := by
  ext g
  rw [MonoidHom.comp_apply, ← transfer_firstEntry, MonoidHom.transfer_def _ default,
    MonoidHom.transfer_def _ default]
  simp [Subgroup.leftTransversals.diff, map_prod]

end FiniteField

section Residue

variable {E : Type} [Field E] [NumberField E] {w : FinPlace E}

open scoped Classical in
/-- The reduction of a unit of `O_w` as a unit of the residue field, and `1` for the other elements
of `E_w`. -/
noncomputable def residueUnit (x : LocField w) : (ResField w)ˣ :=
  if h : IsUnit (residueOrZero x) then h.unit else 1

/-- A unit `x` of the residue field `ResField w` that is the reduction of a local integer
`y : LocInt w` equals `residueUnit z`, where `z : LocField w` is `y` seen in `E_w`. -/
lemma eq_residueUnit {x : (ResField w)ˣ} {y : LocInt w} {z : LocField w}
    (hx : x = residue (LocInt w) y) (hy : (y : LocField w) = z) : x = residueUnit z := by
  have x_eq : (x : ResField w) = residueOrZero z := by rw [hx, ← hy, residueOrZero_coe]
  rw [residueUnit, dite_eq_left (by simp [← x_eq])]
  exact Units.ext x_eq

private lemma reduceGL_mem_iff_mem_residuePreimage {N : ℕ} {P : GL (Fin N) (LocField w) → Prop}
    {H : Subgroup (GL (Fin N) (ResField w))}
    {hP : ∀ k : localIntGL (Fin N) w, reduceGL k ∈ H ↔ P k} {g : localIntGL (Fin N) w} :
    reduceGL g ∈ H ↔ (g : GL (Fin N) (LocField w)) ∈ residuePreimage P H hP :=
  (hP g).trans (and_iff_right g.property).symm

/-- The reduction of `g ∈ GL_N(O_w)` belongs to the residue line stabiliser if and only if
`g` belongs to the corresponding block parahoric. For positive `N`, the blocks have sizes
`1` and `N - 1`. -/
lemma reduceGL_mem_residueLineStabilizer_iff {N : ℕ} {g : localIntGL (Fin N) w} :
    reduceGL g ∈ residueLineStabilizer (ResField w) N ↔
      (g : GL (Fin N) (LocField w)) ∈ blockParahoric (min 1) := by
  unfold residueLineStabilizer blockParahoric
  exact reduceGL_mem_iff_mem_residuePreimage

/-- If the reduction of `g ∈ GL_N(O_w)` stabilises the line of the first basis vector, then its
first entry is the reduction of the first entry of `g`. -/
lemma firstEntry_reduceGL {N : ℕ} [NeZero N] {g : localIntGL (Fin N) w}
    (hg : reduceGL g ∈ residueLineStabilizer (ResField w) N) :
    firstEntry ⟨reduceGL g, hg⟩ = residueUnit ((g : GL (Fin N) (LocField w)) 0 0) :=
  eq_residueUnit rfl rfl

/-- The determinant of the reduction of `g ∈ GL_N(O_w)` is the reduction `residueUnit` of the
determinant of `g`, a unit of `O_w`. -/
lemma det_reduceGL {N : ℕ} (g : localIntGL (Fin N) w) :
    GeneralLinearGroup.det (reduceGL g) =
      residueUnit (g : GL (Fin N) (LocField w)).val.det :=
  eq_residueUnit (RingHom.map_det ..).symm (𝒪[LocField w].subtype.map_det _)

/-- If `g ∈ GL_N(O_w)` lies in the pro-`p` Iwahori subgroup (its reduction is upper triangular with
ones on the diagonal), then the reduction has determinant `1` and first entry `1`. -/
lemma det_firstEntry_reduceGL_eq_one_of_mem_proIwahori {N : ℕ} [NeZero N] {g : localIntGL (Fin N) w}
    (hg : (g : GL (Fin N) (LocField w)) ∈ proIwahori) :
    GeneralLinearGroup.det (reduceGL g) = 1 ∧
      ∀ h_mem : reduceGL g ∈ residueLineStabilizer (ResField w) N,
        firstEntry ⟨reduceGL g, h_mem⟩ = 1 := by
  have entries : ∀ i j : Fin N, j ≤ i →
      reduceGL g i j = (1 : Matrix (Fin N) (Fin N) (ResField w)) i j :=
    (reduceGL_mem_iff_mem_residuePreimage.2 hg : reduceGL g ∈ unitriangular id (ResField w))
  exact ⟨Units.ext (det_eq_one_of_unitriangular entries),
    fun _ ↦ Units.ext ((entries 0 0 le_rfl).trans (one_apply_eq 0))⟩

/-- Let `q = w.q` be the order of the residue field at `w`, let `m ∣ q - 1`, and let `z` generate
the residue units. There is a logarithm modulo `m` to the base `z`: a homomorphism from the residue
units to `ℤ/m` that sends `z` to `1`. -/
lemma exists_residue_log {m : ℕ} (hm : m ∣ w.q - 1) {z : (ResField w)ˣ}
    (hz : ∀ x : (ResField w)ˣ, x ∈ Subgroup.zpowers z) :
    ∃ ind : (ResField w)ˣ →* Multiplicative (ZMod m), ind z = .ofAdd 1 := by
  apply exists_zmod_log_of_dvd_orderOf hz
  rwa [orderOf_eq_card_of_forall_mem_zpowers hz, Nat.card_units, card_ResField]

end Residue

end New.Patching

end LineStabiliserLog

/-!
## Logarithms
-/

section Logarithms

open Finset ZMod

namespace New.Patching

variable {Γ R S : Type*} [Group Γ] [Fintype Γ] [Ring R] [Ring S]
  {m : ℕ} (ρ : Γ →* R) {σ : R →+* S}

/-- The weighted norm `∑ f (c g) ρ g` for a homomorphism `c : Γ → ℤ/m`, as an additive function of
the weight `f : ℤ/m → ℤ`. -/
def weightedSum (c : Γ →* Multiplicative (ZMod m)) : (ZMod m → ℤ) →+ R :=
  .mk' (fun f ↦ ∑ g : Γ, f (c g).toAdd • ρ g) (by simp [add_smul, sum_add_distrib])

private lemma weightedSum_eq_weightedNorm (c : Γ →* Multiplicative (ZMod m)) :
    weightedSum ρ c = TauCeti.weightedNorm ρ c :=
  AddMonoidHom.ext fun f ↦ (TauCeti.weightedNorm_apply ρ c f).symm

lemma weightedSum_one (c : Γ →* Multiplicative (ZMod m)) : weightedSum ρ c 1 = ∑ g : Γ, ρ g := by
  rw [weightedSum_eq_weightedNorm]
  exact TauCeti.weightedNorm_one ρ c

/-- Left multiplication by `ρ g` shifts the weight of the weighted norm `∑ f (c h) ρ h` by
`c g`. -/
lemma mul_weightedSum (c : Γ →* Multiplicative (ZMod m)) (f : ZMod m → ℤ) (g : Γ) :
    ρ g * weightedSum ρ c f = weightedSum ρ c (fun x : ZMod m ↦ f (x - (c g).toAdd)) := by
  rw [weightedSum_eq_weightedNorm]
  exact TauCeti.mul_weightedNorm ρ c f g

/-- Right multiplication by `ρ g` shifts the weight of the weighted norm `∑ f (c h) ρ h` by
`c g`. -/
lemma weightedSum_mul (c : Γ →* Multiplicative (ZMod m)) (f : ZMod m → ℤ) (g : Γ) :
    weightedSum ρ c f * ρ g = weightedSum ρ c (fun x : ZMod m ↦ f (x - (c g).toAdd)) := by
  rw [weightedSum_eq_weightedNorm]
  exact TauCeti.weightedNorm_mul ρ c f g

open scoped Classical in
/-- The sum `∑ ρ h` over the fixed representatives `h` of `Γ / H`. -/
noncomputable def cosetNorm (H : Subgroup Γ) : R := ∑ η : Γ ⧸ H, ρ η.out

private lemma cosetNorm_eq_tauCeti (H : Subgroup Γ) : cosetNorm ρ H = TauCeti.cosetNorm ρ H :=
  (TauCeti.cosetNorm_def ρ H).symm

open scoped Classical in
/-- The sum `∑ ρ h⁻¹` over the fixed representatives `h` of `Γ / H`. -/
noncomputable def cosetNormInv (H : Subgroup Γ) : R := ∑ η : Γ ⧸ H, ρ η.out⁻¹

private lemma cosetNormInv_eq_tauCeti (H : Subgroup Γ) :
    cosetNormInv ρ H = TauCeti.cosetNormInv ρ H :=
  (TauCeti.cosetNormInv_def ρ H).symm

/-- The derivative `∂ = -(∑ ρ h) B(valMinAbs) (∑ ρ h⁻¹)` attached to an additive map `B` on weights
`ℤ/m → ℤ`, where `h` runs over the fixed representatives of `Γ / H`. -/
noncomputable def cosetDerivative (H : Subgroup Γ) (B : (ZMod m → ℤ) →+ R) : R :=
  -(cosetNorm ρ H * B valMinAbs * cosetNormInv ρ H)

private lemma cosetDerivative_eq_tauCeti (H : Subgroup Γ) (B : (ZMod m → ℤ) →+ R) :
    cosetDerivative ρ H B = TauCeti.cosetDerivative ρ H B := by
  rw [cosetDerivative, cosetNorm_eq_tauCeti, cosetNormInv_eq_tauCeti, TauCeti.cosetDerivative_def]

variable {H : Subgroup Γ} [Fintype H]

/-- For `a : H → ℤ/m` on a subgroup `H`, `(∑ ρ h) (L a) (∑ ρ h⁻¹)` and `L a.transfer` have the same
image under `σ`. -/
lemma map_cosetNorm_mul_weightedSum_mul_cosetNormInv (hm : (m : S) = 0)
    (a : H →* Multiplicative (ZMod m)) :
    σ (cosetNorm ρ H * weightedSum (ρ.comp H.subtype) a valMinAbs * cosetNormInv ρ H) =
      σ (weightedSum ρ a.transfer valMinAbs) := by
  rw [cosetNorm_eq_tauCeti, cosetNormInv_eq_tauCeti, weightedSum_eq_weightedNorm,
    weightedSum_eq_weightedNorm]
  exact TauCeti.map_cosetNorm_mul_weightedNorm_mul_cosetNormInv ρ hm a

/-- `(ρ γ - 1) L` and `-∑ ρ g` have the same image under `σ`. -/
lemma map_sub_one_mul_weightedSum_valMinAbs (hm : (m : S) = 0) (c : Γ →* Multiplicative (ZMod m))
    {γ : Γ} (hγ : c γ = .ofAdd 1) :
    σ ((ρ γ - 1) * weightedSum ρ c valMinAbs) = -σ (∑ g : Γ, ρ g) := by
  rw [weightedSum_eq_weightedNorm]
  exact TauCeti.map_sub_one_mul_weightedNorm_valMinAbs ρ hm c hγ

/-- If an additive map `C` on weights `ℤ/m → ℤ` kills every `f (· - k) - f`, then a reduction
modulo `m / (2 k)` kills its value at `valMinAbs`. -/
lemma map_valMinAbs_eq_zero_of_shift {k : ℕ} (hσ : IsReductionMod σ m (2 * k))
    (C : (ZMod m → ℤ) →+ R) (hC : ∀ f : ZMod m → ℤ, C ((fun x : ZMod m ↦ f (x - k)) - f) = 0) :
    σ (C valMinAbs) = 0 :=
  TauCeti.map_valMinAbs_eq_zero_of_shift hσ C hC

/-- `n ∂ (g - 1) ≡ Nm Z` for some `Z` with `L Z = 0`. -/
lemma exists_map_nsmul_mul_sub_one_eq_sum_mul (hm : (m : S) = 0) (a : H →* Multiplicative (ZMod m))
    (B : (ZMod m → ℤ) →+ R)
    (hB : ∀ (f : ZMod m → ℤ) (p : H), B f * ρ p = B fun x : ZMod m ↦ f (x - (a p).toAdd))
    (hB_fixed : ∀ p : H, ρ p * B 1 = B 1) {Ψ L : R} {n : ℕ}
    (hΨ : ∑ p : H, ρ ↑p⁻¹ * Ψ * ρ p = n) (hL : ∀ g : Γ, L * ρ g = L) (hLB : L * B 1 = 0)
    (h_regular : IsSMulRegular R (Fintype.card H)) (g : Γ) :
    ∃ Z : R,
      σ (n • (cosetDerivative ρ H B * (ρ g - 1))) = σ ((∑ k : Γ, ρ k) * Z) ∧
      L * Z = 0 := by
  rw [cosetDerivative_eq_tauCeti]
  exact TauCeti.exists_map_nsmul_mul_sub_one_eq_sum_mul ρ hm a B hB hB_fixed hΨ hL hLB h_regular g

end New.Patching

end Logarithms
