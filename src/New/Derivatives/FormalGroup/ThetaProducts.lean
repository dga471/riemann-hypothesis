module

import Mathlib.Algebra.Order.Star.Real
import TauCeti.NumberTheory.Padics.Coupling.Resolution
import TauCeti.NumberTheory.Padics.Coupling.Scale
import TauCeti.RingTheory.PowerSeries.Rescale
public import New.Derivatives.Divisibility.NormalForm
public import New.Derivatives.FormalGroup.Resolution
public import New.Derivatives.Vacuum.TightFrames
public import Lib.CM.FormalGroup.PrimeNotation
import New.Derivatives.FormalGroup.Exponent

/-!
# The normal form of theta products at non-split primes

The file treats products of theta functions at a prime `p` that is not split in `K = ℚ(√-d)`. Here
`θ` is the theta function of the CM curve, `y` the parameter `C.translatedY` of the curve, composed
with the forms `u† z`, and `E` is `K` with a root of unity adjoined.

The vectors `u` of `Eⁿ` form a resolution of the identity and are integral above `p`. The partner of
an infinite place `τ` of `E` is `-p ^ e τ`, and `Γ_e` is the coupling of the places with their
partners. Congruences modulo `π_p` between powers at a place and conjugation at its partner lead to
a normal form for `∏ θ(u_j† z) ^ m j` times an integral series in the `y(u† z)`.

## Main definitions and results

* `New.Parameters.norm_pow_sub_conj_partner_le`: for `e` in `I_p°`, modulo `π_p`, the `p ^ e`-th
  power at a place `τ` is complex conjugation at its partner `-p ^ e τ`.
* `New.Parameters.exists_hasNormalForm`: at a non-split prime `p`, for a resolution of the identity
  by vectors `u` integral above `p`, the product `∏ θ(u_j† z) ^ m j` times an integral series in the
  `y(u† z)` has the normal form.

Notions from other files:
* `New.piPrime`, `New.piPrimeInt`: the number `π_p`, which is `√-d` if `p = d` and `p` otherwise, in
  `ℂ` and in the valuation ring (through the embedding `ιₚ : ℂ → ℂ_p`).
* `New.chiK`, `New.partnerExponents`: the character `χ_K`, with `χ_K(p) ≠ 1` at non-split `p`, and
  the set `I_p°` of exponents `e`: the odd ones if `p` is inert, all if `p = d`, none if `p` splits.
* `New.IsResolution`: the vectors `u` with multiplicities `m` satisfy `z = ∑ m j (u_j† z) u_j`,
  where `u† z = ∑ conj (τ(u_c)) z_(τ,c)`.
* `New.coupling`, `New.HasNormalForm`: `Γ_e = ∑ z_(τ,c) ^ p ^ e * z_(τ',c)` with `τ'` the partner
  of `τ`, and `F(ϖ z) = W exp (c_ϖ ∑ λ_{e j} Γ_e ^ p ^ j)` with `W` integral.
-/

@[expose] public section

/-! ## Substitution of a linear form -/

section LinearForm

open Finset MvPowerSeries Nat Finsupp

namespace New

variable {p : ℕ} [Fact p.Prime] {X : Type} [Fintype X]

open MvPolynomial

/-- The coefficient of `z ^ D` in `g(∑ c_x z_x)` is `c ^ D g⁽ⁿ⁾(0) / D!` with `n = |D|`, where
`c ^ D = ∏ c_x ^ D_x`, `D! = ∏ D_x!` and `g⁽ⁿ⁾(0)` is `n!` times the `n`-th coefficient of `g`. -/
@[simp] lemma coeff_subst_linearSeries {D : X →₀ ℕ} (c : X → ℂ_[p]) (g : PowerSeries ℂ_[p]) :
    (g.subst (linearSeries c)).coeff D =
      (∏ x : X, c x ^ D x) * (D.degree ! * g.coeff D.degree) / ∏ x : X, ((D x)! : ℂ_[p]) := by
  -- Apply the chain rule to the jet along the monomial `z ^ D`, and evaluate both jets.
  have h_monomial : linSubst (fun _ : Unit ↦ c) (monomial D 1) =
      (∏ x : X, c x ^ D x) • MvPolynomial.X () ^ D.degree := by
    simp only [linSubst, aeval_monomial]
    simp [prod_fintype, smul_pow, prod_smul, prod_pow_eq_pow_sum, degree_eq_sum]
  have h_chain : jetPairing (monomial D 1) (g.subst (linearSeries c)) =
      jetPairing (linSubst (fun _ : Unit ↦ c) (monomial D 1)) g :=
    jet_subst_linearSeries (fun _ : Unit ↦ c) (monomial D 1) g
  rw [h_monomial, X_pow_eq_monomial, map_smul, LinearMap.smul_apply, jetPairing_monomial,
    jetPairing_monomial] at h_chain
  rw [eq_div_iff (Finset.prod_ne_zero_iff.2 fun x _ ↦ mod_cast factorial_ne_zero (D x)), mul_comm]
  simpa [prod_fintype, PowerSeries.coeff] using h_chain

/-- Scaling all variables of `g(∑ c_x z_x)` by `a` is scaling the variable of `g` by `a`. -/
@[simp] lemma rescale_subst_linearSeries {a : ℂ_[p]} (c : X → ℂ_[p]) (g : PowerSeries ℂ_[p]) :
    rescale (fun _ : X ↦ a) (g.subst (linearSeries c)) = (g.rescale a).subst (linearSeries c) := by
  ext D
  simp [coeff_subst_linearSeries, prod_pow_eq_pow_sum, degree_eq_sum, field]

end New

end LinearForm

/-!
## Partners of places and couplings

The congruence for powers at partners compares two ring maps on generators of `𝓞 E`. It turns the
identity `∑ m_j τ(u_{j,c}) (u_j† z) = z_(τ,c)` into the congruence for the coupling.
-/

section Partner

open MvPowerSeries ComplexConjugate NumberField Finset

namespace New

/-- An element of the valuation ring of `ℂ_p` is divisible by `π_p` (`√-d` if `p = d`, else `p`)
exactly when its norm is at most that of `π_p`. -/
lemma piPrimeInt_dvd_iff {d p : ℕ} [PrimeSevenModEight d] [Fact p.Prime] [PadicPlace p]
    {x : valRingCp p} : piPrimeInt d ∣ x ↔ ‖(x : ℂ_[p])‖ ≤ ‖ιₚ (piPrime d p)‖ :=
  valRingCp.dvd_iff_norm_le

namespace Parameters

/-- The partner `-p ^ e τ` of an infinite place `τ` of `E`. Here `P` fixes the prime `d` and the
modulus `q₀`, and `E = P.E s` is `K = ℚ(√-d)` with a root of unity of order `q₁ = P.q₁ s` adjoined,
`s` being the level in the tower of these fields. The infinite places `P.Φ s` of `E` form the group
`Gal(E/K) = (ℤ/q₁)ˣ`, and the partner is the product of `τ` with `P.placeOfInt s (-p ^ e)`, the
place of the class of `-p ^ e` modulo `q₁` (the identity if this class is not a unit). -/
noncomputable def partner (P : Parameters) (s p e : ℕ) (τ : P.Φ s) : P.Φ s :=
  P.placeOfInt s (-p ^ e) * τ

variable {P : Parameters} {s p : ℕ} [Fact p.Prime] [PadicPlace p]

variable (P) in
/-- Let `p` be non-split in `K = ℚ(√-d)` (`χ_K(p) ≠ 1`) and let `ϖ` have valuation
`ρ_p = varpiValuation P.d p`, which is `1 / (p² - 1)` if `p` is inert and `1 / (2 p - 2)` if
`p = d`. Then `c_ϖ π_p` has valuation `1 / (p - 1)`, where `c_ϖ = ϖ ^ (p + 1) / p` and `π_p` is
`√-d` if `p = d` and `p` otherwise. -/
lemma norm_pow_succ_div_mul_piPrimeInt (hp : chiK P.d p ≠ 1) {ϖ : ℂ_[p]}
    (hϖ : ‖ϖ‖ = p ^ (-varpiValuation P.d p)) :
    ‖ϖ ^ (p + 1) / p * (piPrimeInt P.d : valRingCp p)‖ = p ^ (-(1 / (p - 1)) : ℝ) := by
  rw [one_div]
  obtain ⟨rfl, -⟩ | ⟨h_ne, h_split | h_inert⟩ := chiK_cases P.d p
  · exact TauCeti.norm_pow_succ_div_mul_eq_rpow_of_norm_eq_rpow_neg_half
      (by rw [hϖ, varpiValuation_self]; congr 2; ring)
      (by simpa [piPrimeValuation_self] using norm_piPrimeInt P.d)
  · exact absurd h_split hp
  · rw [varpiValuation_of_inert h_inert] at hϖ
    simpa [piPrimeInt, piPrime, h_ne] using TauCeti.norm_pow_succ_div_mul_prime_eq_rpow hϖ

/-- Let `E = P.E s` be `K = ℚ(√-d)` (`d = P.d`) with a root of unity of order `q₁ = P.q₁ s`
adjoined, `s` being the level in the tower of these fields. Let `e` be in
`I_p° = partnerExponents P.d p`. Let `τ : P.Φ s` be an infinite place of `E`, and
`τ' = -p ^ e τ = P.partner s p e τ` its partner: the product of `τ` with the class of `-p ^ e` in
the group `Gal(E/K) = (ℤ/q₁)ˣ` of places. Then `τ(α) ^ p ^ e ≡ conj (τ'(α))` modulo `π_p` for `α` in
`𝓞 E`. -/
lemma norm_pow_sub_conj_partner_le {e : ℕ} (he : e ∈ partnerExponents P.d p) (τ : P.Φ s)
    (α : 𝓞 (P.E s)) :
    ‖ιₚ (Φ τ α) ^ p ^ e - ιₚ (conj (Φ (P.partner s p e τ) α))‖ ≤ ‖ιₚ (piPrime P.d p)‖ := by
  -- Both sides are ring maps to `𝒪 / π_p`. By `forall_map_galOfPlaceInt_eq_pow_iff` it suffices
  -- that they agree at the root of unity, which holds by the choice of the partner, and at `√-d`.
  let toValRing : 𝓞 (P.E s) →+* valRingCp p :=
    ((ιₚ.comp (Φ τ)).comp (algebraMap (𝓞 (P.E s)) (P.E s))).codRestrict (valRingCp p)
      fun x ↦ (norm_ringOfIntegers_le (ιₚ.comp (Φ τ)) x :)
  have h_coe (x : 𝓞 (P.E s)) : (toValRing x : ℂ_[p]) = ιₚ (Φ τ x) := rfl
  let modPiPrime : valRingCp p →+* valRingCp p ⧸ Ideal.span {piPrimeInt P.d} := reducePiPrime P.d
  have h_mod_eq_zero (x : valRingCp p) :
      modPiPrime x = 0 ↔ ‖(x : ℂ_[p])‖ ≤ ‖ιₚ (piPrime P.d p)‖ := by
    rw [Ideal.Quotient.eq_zero_iff_dvd, piPrimeInt_dvd_iff]
  have h_sqrt :
      (chiK P.d p : valRingCp p ⧸ Ideal.span {piPrimeInt P.d}) ^ e * (-1 : ℤ) *
        modPiPrime (toValRing (P.sqrtNegDInE s)) = modPiPrime (toValRing (P.sqrtNegDInE s)) := by
    obtain h_eq | ⟨h_inert, h_odd⟩ := mem_partnerExponents.1 he
    · -- For `p = d` the image of `√-d` is `π_p`; for inert `p` the symbol is `-1` and `e` is odd.
      have h_zero : modPiPrime (toValRing (P.sqrtNegDInE s)) = 0 := by
        rw [h_mod_eq_zero, h_coe, coe_sqrtNegDInE, phi_algebraMap, QuadField.sqrtNegD_coe, piPrime,
          ite_eq_left h_eq]
      rw [h_zero, mul_zero]
    · simp [h_inert, h_odd.neg_one_pow]
  have h_frob : modPiPrime (toValRing (galOfPlaceInt (P.placeOfInt s (-p ^ e)) (star α))) =
      modPiPrime (toValRing α) ^ p ^ e := by
    have hp_not_dvd : ¬p ∣ P.q₁ s := fun h_dvd ↦
      chiK_ne_one_of_mem_partnerExponents he (P.chiK_eq_one_of_dvd h_dvd)
    simpa using (forall_map_galOfPlaceInt_eq_pow_iff hp_not_dvd (modPiPrime.comp toValRing) e
      (.inr ⟨rfl, rfl⟩ : IsIdOrConjWithSign (starRingAut (R := 𝓞 (P.E s))) (-1))).2
      ⟨by rw [neg_one_mul], h_sqrt⟩ (star α)
  have h_partner : (toValRing (galOfPlaceInt (P.placeOfInt s (-p ^ e)) (star α)) : ℂ_[p]) =
      ιₚ (conj (Φ (P.partner s p e τ) α)) := by
    rw [h_coe, coe_galOfPlaceInt, ← phi_mul, coe_star_ringOfIntegers, map_star_complex, partner,
      mul_comm τ, starRingEnd_apply]
  rw [← h_partner]
  exact (h_mod_eq_zero (toValRing α ^ p ^ e - _)).1 (by rw [map_sub, map_pow, h_frob, sub_self])

/-- Let `E = P.E s` be `K = ℚ(√-d)` (`d = P.d`) with a root of unity of order `q₁ = P.q₁ s`
adjoined, `s` being the level in the tower of these fields. Let `e` be in
`I_p° = partnerExponents P.d p`. Let `τ : P.Φ s` be an infinite place of `E`, and
`τ' = -p ^ e τ = P.partner s p e τ` its partner: the product of `τ` with the class of `-p ^ e` in
the group `Gal(E/K) = (ℤ/q₁)ˣ` of places. Then `conj (τ(y)) ^ p ^ e ≡ τ'(y)` modulo `π_p` for `y` in
`E` integral at all primes above `p`. -/
lemma norm_conj_pow_sub_partner_le {e : ℕ} (he : e ∈ partnerExponents P.d p) (τ : P.Φ s)
    {y : P.E s} (hy : IsIntegralAbove p y) :
    ‖ιₚ (conj (Φ τ y)) ^ p ^ e - ιₚ (Φ (P.partner s p e τ) y)‖ ≤ ‖ιₚ (piPrime P.d p)‖ := by
  -- Write `y = α / N` with `N` prime to `p`, use the congruence for `conj α`, and cancel the unit
  -- `N ^ p ^ e ≡ N`.
  obtain ⟨N, hN, h_integral⟩ := isIntegralAbove_iff_exists_coprime_denominator.mp hy
  let α : 𝓞 (P.E s) := ⟨(N : P.E s) * y, h_integral⟩
  have hα : N * y = (α : P.E s) := rfl
  let a : valRingCp p := ⟨ιₚ (conj (Φ τ y)), hy.norm_conj_le_one _⟩
  let b : valRingCp p := ⟨ιₚ (Φ (P.partner s p e τ) y), hy.norm_le_one (ιₚ.comp _)⟩
  have h_int : piPrimeInt P.d ∣ (N * a) ^ p ^ e - N * b := by
    simpa [piPrimeInt_dvd_iff, a, b, ← hα, coe_star_ringOfIntegers, map_star_complex] using
      norm_pow_sub_conj_partner_le he τ (star α)
  have h_fermat : piPrimeInt P.d ∣ (N : valRingCp p) ^ p ^ e - N := by
    have h_mod : (p : ℤ) ∣ (N : ℤ) ^ p ^ e - N :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by simp [ZMod.pow_card_pow])
    -- `exact_mod_cast t` elaborates `t` without the goal as expected type, which is faster here
    exact (piPrimeInt_dvd_natCast P.d).trans
      (by exact_mod_cast map_dvd (Int.castRingHom (valRingCp p)) h_mod)
  have h_unit : IsUnit ((N : valRingCp p) ^ p ^ e) :=
    (isUnit_integer_iff_norm_eq_one.2 (hN.norm_natCast_eq_one ℂ_[p])).pow _
  have h_mul : piPrimeInt P.d ∣ (N : valRingCp p) ^ p ^ e * (a ^ p ^ e - b) := by
    have h_split : (N : valRingCp p) ^ p ^ e * (a ^ p ^ e - b) =
        (N * a) ^ p ^ e - N * b - (N ^ p ^ e - N) * b := by ring
    rw [h_split]
    exact h_int.sub (h_fermat.mul_right b)
  exact (piPrimeInt_dvd_iff (x := a ^ p ^ e - b)).1 (h_unit.dvd_mul_left.1 h_mul)

end Parameters

end New

end Partner

/-!
## The normal form of products of theta functions

Each theta factor at `ϖ z` is an integral series times `exp (c_ϖ Ξ(u† z))`. Modulo `π_p` the
`p`-th power is additive, so the exponents add up to a combination of powers of the couplings.
-/

section NormalForm

open MvPowerSeries WithPiTopology

namespace New
variable {p : ℕ} [Fact p.Prime]

/-- For a linear form `L = ∑ ν_x z_x` with integral coefficients, `g(L)` at `ϖ z` is the series
`g(ϖ t)` at `t = L`. -/
lemma rescale_subst_linearSeries_coe {X : Type} [Fintype X] (ϖ : ℂ_[p]) (g : PowerSeries ℂ_[p])
    (ν : X → valRingCp p) :
    (g.subst (linearSeries fun x : X ↦ (ν x : ℂ_[p]))).rescale (fun _ : X ↦ ϖ) =
      (g.rescale ϖ).subst (seriesToCp (linearSeries ν)) := by
  rw [rescale_subst_linearSeries]
  simp [linearSeries]

/-- The inclusion `seriesToCp` of integral series commutes with substituting a series `L` without
constant term into a series `G` in one variable. -/
lemma seriesToCp_subst {X : Type} {L : MvPowerSeries X (valRingCp p)} (hL : constantCoeff L = 0)
    (G : PowerSeries (valRingCp p)) :
    seriesToCp (G.subst L) = PowerSeries.subst (seriesToCp L) (seriesToCp G) :=
  PowerSeries.map_subst (.of_constantCoeff_zero hL) G

namespace CMLattice
variable {d : ℕ} (C : CMLattice d) [PadicPlace p] {I X : Type} [Fintype I]
  [Fintype X] {μ : I → X → valRingCp p} {ϖ : ℂ_[p]}

/-- Let `d ≡ 7 mod 8` be prime, `C` a lattice with complex multiplication by the integers of
`ℚ(√-d)` and a point `t` of order two with `a₁² = 12 ℘(t)`, and `y` the Taylor series at `0`, read
in `ℂ_p` by `ιₚ`, of `C.translatedY z = (℘'(z + t) - a₁ (℘(z + t) - ℘(t))) / 2`. Let `μ_i` be
integral linear forms and `v(ϖ) ≥ ρ_p = varpiValuation d p`. Then a series `H` in
`C.multiSeriesRing`, the ring of integral series in the `y(μ_i z)`, is integral at `ϖ z`: `H(ϖ z)`
is in the range of `seriesToCp`, the inclusion of series over the integers of `ℂ_p`. -/
lemma rescale_mem_range_of_mem_multiSeriesRing [PrimeSevenModEight d]
    (hϖ : ‖ϖ‖ ≤ p ^ (-varpiValuation d p))
    {H : MvPowerSeries X ℂ_[p]} (hH : H ∈ C.multiSeriesRing fun (i : I) (x : X) ↦ (μ i x : ℂ_[p])) :
    H.rescale (fun _ : X ↦ ϖ) ∈ seriesToCp.range := by
  -- `y(ϖ w) = Y(w)` with `Y` integral, so `G(y(μ z))` at `ϖ z` is `G(Y(μ z))`.
  obtain ⟨G, hG⟩ := C.mem_multiSeriesRing_iff.1 (C.rescale_mem_multiSeriesRing ϖ hH)
  obtain ⟨Y, hY⟩ : PowerSeries.rescale ϖ (taylorVia ιₚ C.translatedY) ∈ seriesToCp.range :=
    C.rescale_mem_range_seriesToCp hϖ C.isSeriesGenerator_translatedY.generator_mem
  have hY_zero : constantCoeff Y = 0 := by simpa using congrArg constantCoeff hY
  let Z (i : I) : MvPowerSeries X (valRingCp p) := PowerSeries.subst (linearSeries (μ i)) Y
  have hZ (i : I) : seriesToCp (Z i) = rescale (fun _ ↦ ϖ)
      ((taylorVia ιₚ C.translatedY).subst (linearSeries fun x ↦ (μ i x : ℂ_[p]))) := by
    rw [rescale_subst_linearSeries_coe, ← hY, seriesToCp_subst (constantCoeff_linearSeries _)]
  have h_subst : HasSubst Z := hasSubst_of_constantCoeff_zero fun i ↦
    PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_linearSeries _) Y hY_zero
  refine ⟨G.subst Z, ?_⟩
  rw [← hG, map_subst h_subst]
  simp only [hZ, rescale_subst_linearSeries_eq_subst_smul, Pi.smul_apply]

end CMLattice

private lemma seriesToCp_couplingSum {Φ c : Type} [Fintype Φ] [Fintype c]
    {S : Set ℕ} {pr : ℕ → Φ → Φ} {l : ℕ → ℕ → valRingCp p} :
    seriesToCp (couplingSum S pr l : MvPowerSeries (Φ × c) (valRingCp p)) =
      MvPowerSeries.couplingSum p S pr (fun e j ↦ (l e j : ℂ_[p])) := by
  ext d
  rw [coeff_map, MvPowerSeries.coeff_couplingSum (Fact.out : p.Prime).one_lt,
    MvPowerSeries.coeff_couplingSum (Fact.out : p.Prime).one_lt, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [coeff_smul, map_mul, ← coeff_map, map_pow, map_coupling]
  rfl

private lemma hasNormalForm_of_mvPowerSeries {Φ c : Type} [Fintype Φ] [Fintype c]
    {S : Set ℕ} {pr : ℕ → Φ → Φ} {ϖ : ℂ_[p]} {l : ℕ → ℕ → valRingCp p}
    {F : MvPowerSeries (Φ × c) ℂ_[p]}
    (hF : MvPowerSeries.HasNormalForm p S pr ϖ (fun e j ↦ (l e j : ℂ_[p])) F) :
    HasNormalForm S pr ϖ l F := by
  obtain ⟨W, hW, h_eq⟩ := MvPowerSeries.hasNormalForm_iff.1 hF
  have hW_eq : seriesToCp (fun d ↦ ⟨coeff d W, hW d⟩) = W := by ext d; rfl
  exact ⟨fun d ↦ ⟨coeff d W, hW d⟩, by simpa [expSubst, seriesToCp_couplingSum, hW_eq] using h_eq⟩

namespace Parameters

/-- Let `E = P.E s` be `K = ℚ(√-d)` with a root of unity of order `q₁ = P.q₁ s` adjoined, `p` a
prime not split in `K` (`chiK P.d p ≠ 1`), `I_p° = partnerExponents P.d p`, and for an infinite
place `τ` of `E` let its partner `τ' = -p ^ e τ` be the product of `τ` with the class of `-p ^ e` in
the group `Gal(E/K) = (ℤ/q₁)ˣ` of places. There are `ϖ` of valuation `ρ_p = varpiValuation P.d p`
and integers `λ_{e j}` of `ℂ_p`, with the `λ_{e 0}` for odd `e` units if `p` is inert, such that the
following holds. Take any resolution of the identity by vectors `u_j` of `Eⁿ`, taken `m_j` times and
integral above `p`. Then the product `∏ θ(u_j† z) ^ m_j` times an integral series in the `y(u_j† z)`
has the normal form. -/
lemma exists_hasNormalForm (P : Parameters) (s : ℕ) [PadicPlace p] (hp : chiK P.d p ≠ 1) :
    ∃ (ϖ : ℂ_[p]) (l : ℕ → ℕ → valRingCp p),
    ‖ϖ‖ = p ^ (-varpiValuation P.d p) ∧
    (chiK P.d p = -1 → ∀ e : ℕ, Odd e → IsUnit (l e 0)) ∧
    ∀ {n J : Type} [Fintype n] [DecidableEq n] [Fintype J] (u : J → n → P.E s) (m : J → ℕ),
      IsResolution u m → (∀ (j : J) (i : n), IsIntegralAbove p (u j i)) →
        ∀ H ∈ P.cmCurve.multiSeriesRing (daggerForms u),
          HasNormalForm (partnerExponents P.d p) (P.partner s p) ϖ l
            (P.cmCurve.thetaProd (daggerForms u) m * H) := by
  obtain ⟨ϖ, Ξ, W, l, hϖ, hΞ_zero, h_theta, hΞ, h_unit⟩ := P.cmCurve.exists_exponent_tsum hp
  refine ⟨ϖ, l, hϖ, h_unit, ?_⟩
  intro n J _ _ _ u m h_res hu H hH
  let μ (j : J) (x : P.Φ s × n) : valRingCp p :=
    ⟨daggerForms u j x, (hu j x.2).norm_conj_le_one _⟩
  let ν (j : J) (x : P.Φ s × n) : valRingCp p :=
    ⟨ιₚ (Φ x.1 (u j x.2)), (hu j x.2).norm_le_one (ιₚ.comp _)⟩
  have hL (j : J) : constantCoeff (linearSeries (μ j)) = 0 := constantCoeff_linearSeries _
  have h_res' (x y : P.Φ s × n) :
      piPrimeInt P.d ∣ (∑ j : J, (m j : valRingCp p) * ν j x * μ j y) -
        (if x = y then 1 else 0) := by
    have h0 : ∑ j : J, (m j : valRingCp p) * ν j x * μ j y = if x = y then 1 else 0 := by
      ext
      simpa [μ, ν, daggerForms, mul_assoc, apply_ite] using congrArg ιₚ (h_res x y)
    rw [h0, sub_self]
    exact dvd_zero _
  have h_partner' {e : ℕ} (he : e ∈ partnerExponents P.d p) (j : J) (x : P.Φ s × n) :
      piPrimeInt P.d ∣ μ j x ^ p ^ e - ν j (P.partner s p e x.1, x.2) := by
    rw [piPrimeInt_dvd_iff, AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow]
    exact norm_conj_pow_sub_partner_le he x.1 (hu j x.2)
  set T : PowerSeries (valRingCp p) :=
    ∑' x : partnerExponents P.d p × ℕ,
      l x.1 x.2 • (PowerSeries.X ^ p ^ (x.1 : ℕ) * PowerSeries.X) ^ p ^ x.2
  have h_sum (i : J) :
      HasSum (fun x : partnerExponents P.d p × ℕ ↦
          l x.1 x.2 • (linearSeries (μ i) ^ p ^ (x.1 : ℕ) * linearSeries (μ i)) ^ p ^ x.2)
        (T.subst (linearSeries (μ i))) := by
    have h_subst : PowerSeries.HasSubst (linearSeries (μ i)) := .of_constantCoeff_zero (hL i)
    have h_cont : Continuous (PowerSeries.substAlgHom (R := valRingCp p) h_subst) := by
      rw [PowerSeries.coe_substAlgHom]
      exact continuous_subst_of_constantCoeff_eq_zero fun _ ↦ hL i
    rw [← PowerSeries.coe_substAlgHom h_subst]
    simpa only [Function.comp_def, map_smul, map_pow, map_mul, PowerSeries.substAlgHom_X] using
      (summable_smul_X_pow_mul_X_pow (partnerExponents P.d p) l).hasSum.map _ h_cont
  have h_tsum : C (piPrimeInt P.d) ∣
      ∑ i : J, (m i : MvPowerSeries (P.Φ s × n) (valRingCp p)) * T.subst (linearSeries (μ i)) -
        couplingSum (partnerExponents P.d p) (P.partner s p) l := by
    refine C_dvd_of_hasSum ((hasSum_sum fun i _ ↦ (h_sum i).mul_left _).sub hasSum_couplingSum) ?_
    rintro ⟨⟨e, he⟩, j⟩
    simp only [smul_eq_C_mul, mul_left_comm _ (C (l e j)), ← Finset.mul_sum, ← mul_sub]
    refine dvd_mul_of_dvd_right ?_ _
    simpa only [linearSeries, smul_eq_C_mul] using
      MvPowerSeries.C_dvd_sum_sub_coupling_pow Fact.out (piPrimeInt_dvd_natCast P.d) j
        h_res' (h_partner' he)
  have h_congr : C (piPrimeInt P.d) ∣ ∑ i : J, m i • Ξ.subst (linearSeries (μ i)) -
      couplingSum (partnerExponents P.d p) (P.partner s p) l := by
    have h_rep : C (piPrimeInt P.d) ∣
        ∑ i : J, (m i : MvPowerSeries (P.Φ s × n) (valRingCp p)) *
          (Ξ.subst (linearSeries (μ i)) - T.subst (linearSeries (μ i))) := by
      refine Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_right ?_ _
      obtain ⟨G, hG⟩ := hΞ
      have hs : PowerSeries.HasSubst (linearSeries (μ i)) := .of_constantCoeff_zero (hL i)
      exact ⟨G.subst (linearSeries (μ i)), by
        rw [← PowerSeries.subst_sub hs, hG, ← smul_eq_C_mul, ← PowerSeries.smul_eq_C_mul,
          PowerSeries.subst_smul hs]⟩
    simpa only [nsmul_eq_mul, mul_sub, Finset.sum_sub_distrib, sub_add_sub_cancel] using
      h_rep.add h_tsum
  obtain ⟨V, hV⟩ : H.rescale (fun _ : P.Φ s × n ↦ ϖ) ∈ seriesToCp.range :=
    P.cmCurve.rescale_mem_range_of_mem_multiSeriesRing (μ := μ) hϖ.le hH
  have h_lin (i : J) : linearSeries (daggerForms u i) = seriesToCp (linearSeries (μ i)) := by
    simp [linearSeries, μ]
  rw [mul_comm, CMLattice.thetaProd]
  refine hasNormalForm_of_mvPowerSeries
    (MvPowerSeries.HasNormalForm.mul_prod_subst_pow_of_norm_coeff_sub_le
      (s := Finset.univ) (m := m) (r := ‖ιₚ (piPrime P.d p)‖)
      (L := fun i ↦ linearSeries (daggerForms u i))
      (W := seriesToCp W)
      (G := ⟨seriesToCp Ξ, RingHom.mem_ker.2 (by
        rw [PowerSeries.constantCoeff, seriesToCp, MvPowerSeries.constantCoeff_map,
          ← PowerSeries.constantCoeff, hΞ_zero, map_zero])⟩)
      (by simpa [expSubst] using h_theta)
      (fun k ↦ (PowerSeries.coeff k W).2)
      (fun i _ d hd ↦ by
        by_contra hdeg
        refine hd ?_
        change coeff d (linearSeries (daggerForms u i)) = 0
        simp only [linearSeries, map_sum, coeff_smul, coeff_X]
        exact Finset.sum_eq_zero fun x _ ↦ by
          split_ifs with h
          · exact absurd (by simp [h]) hdeg
          · exact mul_zero _)
      (fun i _ d ↦ by rw [h_lin, coeff_map]; exact (coeff d (linearSeries (μ i))).2)
      (fun d ↦ by rw [← hV, coeff_map]; exact (coeff d V).2)
      (by
        have h_norm := P.norm_pow_succ_div_mul_piPrimeInt hp hϖ
        rw [norm_mul, one_div] at h_norm
        exact h_norm.le)
      (fun d ↦ ?_))
  have h_sub : (∑ i : J, m i • PowerSeries.subst (linearSeries (daggerForms u i)) (seriesToCp Ξ)) -
      MvPowerSeries.couplingSum p (partnerExponents P.d p) (P.partner s p)
        (fun e j ↦ (l e j : ℂ_[p])) =
      seriesToCp (∑ i : J, m i • Ξ.subst (linearSeries (μ i)) -
        couplingSum (partnerExponents P.d p) (P.partner s p) l) := by
    simp only [h_lin, ← seriesToCp_subst (hL _), ← seriesToCp_couplingSum, map_sub, map_sum,
      map_nsmul]
  obtain ⟨Q, hQ⟩ := h_congr
  rw [h_sub, hQ, coeff_map]
  exact piPrimeInt_dvd_iff.1 (by rw [coeff_C_mul]; exact dvd_mul_right _ _)

end Parameters

end New

end NormalForm
