module

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Topology.ExtendFrom
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.TendstoOfTendstoExp
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.PrimeDensity
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.BoundedCoefficients
import TauCeti.NumberTheory.ArithmeticDirichletSeries.ResidueDegree
public import Lib.ClassField.Places.Ideles

/-!
# Euler products over primes of a number field and densities at primes of degree one

This file treats Hecke characters of a number field `K`, given by their finite part `ψ`, a
character of the finite ideles `(𝔸f K)ˣ`, and Euler products with coefficients `a v`, `‖a v‖ ≤ 1`,
over the primes `v` of `K`, as functions of a real variable `s > 1`.

* `New.IsHeckeOfType`: `ψ` has open kernel and `ψ x * ∏ w, (Φ w x / ‖Φ w x‖) ^ n w = 1` on `Kˣ`;
  `New.heckeCoeff ψ S` is the value of `ψ` at the local idele of the chosen uniformiser for `v ∉ S`,
  and `0` for `v ∈ S`.
* `New.eulerProd`: the product `∏ (1 - a v * q ^ (-s))⁻¹`, defined as `exp` of a sum of logarithms;
  `New.hasProd_eulerProd` says that it is the limit of the partial products.
* `New.hasSum_eulerProd`: for a completely multiplicative function on ideals, of modulus at most
  `1`, the product equals the Dirichlet series.
* `New.HasPrimeDensity`: the Dirichlet mean of `a` over the primes of degree one. Densities are
  linear and monotone (`New.HasPrimeDensity.sum`, `New.HasPrimeDensity.re_le_re`).
* `New.hasPrimeDensity_of_tendsto`: the density is read off from the order of the pole or zero of
  the product at `1`.

Here `New.FinPlace K` is the type of nonzero primes of `𝓞 K`, `q = v.q` is the absolute norm of
`v`, and degree one means that `q` is prime. The analytic results are delegated to
`TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.BoundedCoefficients` and
`TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.PrimeDensity`.

## Relation to the literature

Known; see `Lib.ClassField.HeckeL.ContinuationAtOne` for sources.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain.HeightOneSpectrum Filter Topology Complex Finset Ideal Module
  ContinuousAt Set Asymptotics

namespace New

variable {K : Type*} [Field K] [NumberField K]
  (ψ : (𝔸f K)ˣ →* ℂˣ) (n : InfinitePlace K → ℤ) (a b : FinPlace K → ℂ) {s : ℝ}

/-- The character `ψ` of the finite ideles is the finite part of a Hecke character of type `n`,
where `n` gives an integer exponent `n w` to each infinite place `w`: the kernel of `ψ` is open,
and `ψ x * ∏ w, (Φ w x / ‖Φ w x‖) ^ n w = 1` for `x ∈ Kˣ`, with `Φ w` the chosen complex embedding
inducing `w` and `x` read as a finite idele by the diagonal embedding. -/
def IsHeckeOfType [PlaceEmbedding K] : Prop :=
  ψ.ker.IsOpen ∧
  ∀ x : Kˣ, ψ (principalIdele x) * ∏ w : InfinitePlace K, (Φ w x.val / ‖Φ w x‖) ^ n w = 1

/-- `ψ` is unramified at the finite place `v`: it is `1` on the units of the completion `K_v` of
valuation `1`, read as finite ideles by `New.locIdele v`. -/
def CharUnramifiedAt (v : FinPlace K) : Prop :=
  ∀ u : (LocField v)ˣ, Valued.v u.val = 1 → ψ (locIdele v u) = 1

/-- The function on finite places sending `v ∉ S` to the value of `ψ` at the local idele of the
chosen uniformiser `uniformizer v` of `K_v`, and `v ∈ S` to `0`. -/
def heckeCoeff (S : Set (FinPlace K)) : FinPlace K → ℂ :=
  indicator Sᶜ fun v : FinPlace K ↦ (ψ (locIdele v (uniformizer v))).val

/-- The Euler product `∏ (1 - a v * q ^ (-s))⁻¹` over the primes `v` of `K`, with `q = v.q` the norm
of `v`, as a function of real `s`. It is written `exp (-∑' v, log (1 + -(a v * q ^ (-s))))`, in the
form `log (1 + w)` of Mathlib's bounds for the logarithm. The value at `s` is the limit of this
expression at `s` within `(1, ∞)`: for `‖a v‖ ≤ 1` and `s > 1` it is the expression itself
(`New.eulerProd_eq_exp`, `New.hasProd_eulerProd`), at `s = 1` it is the limit from the right if that
exists, and for `s < 1` it has no meaning. With `a = heckeCoeff ψ S` and `ψ` unramified at every
`v ∉ S` it is the Euler product of the Hecke `L`-function of `ψ` without the factors at `S`. -/
def eulerProd : ℝ → ℂ :=
  extendFrom (Set.Ioi 1) fun s : ℝ ↦
    exp (-∑' v : FinPlace K, Complex.log (1 + -(a v * v.q ^ (-s : ℂ))))

/-- The Dirichlet mean of `a` over the primes of degree one (those of prime norm `q`) is `l`, with
a bounded error: for `s > 1` near `1` the series `∑ a v * q ^ (-s)` over these primes converges,
and its sum is `l * log (1 / (s - 1)) + x s` with `x` bounded as `s → 1⁺`. -/
def HasPrimeDensity (l : ℂ) : Prop :=
  ∃ x : ℝ → ℂ,
    -- `∑ a v * q ^ (-s) = -l * log (s - 1) + O(1)` as `s → 1⁺`, over the `v` whose norm `q` is
    -- prime
    x =O[𝓝[>] 1] (1 : ℝ → ℝ) ∧
    ∀ᶠ s : ℝ in 𝓝[>] 1,
      HasSum (fun v : FinPlace K ↦ ite v.q.Prime (a v) 0 * v.q ^ (-s : ℂ))
        (x s - l * Real.log (s - 1))

variable {a b} {l l' : ℂ}

private lemma div_absNorm_cpow_eq (v : FinPlace K) (x s : ℂ) :
    x / (Ideal.absNorm v.asIdeal : ℂ) ^ s = x * v.q ^ (-s) := by
  rw [cpow_neg, div_eq_mul_inv]

private lemma neg_tsum_log_eq (a : FinPlace K → ℂ) (t : ℝ) :
    -∑' v : FinPlace K, Complex.log (1 + -(a v * v.q ^ (-t : ℂ))) =
      ∑' v : FinPlace K, -Complex.log (1 - a v / (Ideal.absNorm v.asIdeal : ℂ) ^ (t : ℂ)) := by
  simp only [tsum_neg, div_absNorm_cpow_eq, sub_eq_add_neg]

private lemma eulerProd_eq_primeEulerProduct (ha : ∀ v : FinPlace K, ‖a v‖ ≤ 1) (hs : 1 < s) :
    eulerProd a s = TauCeti.primeEulerProduct a s := by
  have h_cont : ContinuousAt
      (fun t : ℝ ↦ exp (-∑' v : FinPlace K, Complex.log (1 + -(a v * v.q ^ (-t : ℂ))))) s := by
    simpa only [neg_tsum_log_eq] using
      ((TauCeti.continuousOn_tsum_neg_log_one_sub_div_absNorm_cpow ha).continuousAt
        (Ioi_mem_nhds hs)).cexp
  rw [eulerProd, extendFrom_eq (subset_closure hs) h_cont.continuousWithinAt.tendsto,
    TauCeti.primeEulerProduct_eq_exp ha (by rwa [ofReal_re]), neg_tsum_log_eq]

private lemma hasPrimeDensity_iff_tauCeti :
    HasPrimeDensity a l ↔ TauCeti.HasPrimeDensity a l := by
  classical
  have h_term (s : ℝ) :
      (fun v : FinPlace K ↦ ite v.q.Prime (a v) 0 * v.q ^ (-s : ℂ)) =
        fun v : FinPlace K ↦
          (TauCeti.higherDegreePrimes K)ᶜ.indicator a v / (Ideal.absNorm v.asIdeal : ℂ) ^ (s : ℂ) := by
    ext v
    rw [div_absNorm_cpow_eq, Set.indicator_apply]
    simp only [Set.mem_compl_iff, TauCeti.notMem_higherDegreePrimes_iff_prime_absNorm]
  rw [HasPrimeDensity, TauCeti.hasPrimeDensity_iff]
  constructor
  · rintro ⟨x, hx_bdd, hx_sum⟩
    refine ⟨hx_sum.mono fun s hs ↦ by rw [← h_term s]; exact hs.summable, ?_⟩
    refine hx_bdd.congr' (hx_sum.mono fun s hs ↦ ?_) .rfl
    dsimp only
    rw [TauCeti.degreeOnePrimeSum_def, ← h_term s, hs.tsum_eq, one_div, Real.log_inv]
    push_cast
    ring
  · rintro ⟨h_sum, h_bdd⟩
    refine ⟨fun s ↦ TauCeti.degreeOnePrimeSum a s - l * Real.log (1 / (s - 1)), h_bdd, ?_⟩
    filter_upwards [h_sum] with s hs
    rw [h_term s]
    convert hs.hasSum using 1
    rw [TauCeti.degreeOnePrimeSum_def, one_div, Real.log_inv]
    push_cast
    ring

/-- If `‖a v‖ ≤ 1` and `s > 1`, the series `∑ v, log (1 - a v * q ^ (-s))` converges, its sum is
continuous at `s`, and `New.eulerProd a s` is the exponential of minus this sum. -/
@[local simp]
lemma eulerProd_eq_exp (ha : ∀ v : FinPlace K, ‖a v‖ ≤ 1) (hs : 1 < s) :
    let logFactor (s : ℝ) (v : FinPlace K) : ℂ := Complex.log (1 + -(a v * v.q ^ (-s : ℂ)))
    eulerProd a s = exp (-∑' v : FinPlace K, logFactor s v) ∧
    Summable (logFactor s) ∧
    ContinuousAt (fun t : ℝ ↦ -∑' v : FinPlace K, logFactor t v) s := by
  intro logFactor
  have h_sum : Summable (logFactor s) := by
    simpa only [logFactor, neg_neg, div_absNorm_cpow_eq, sub_eq_add_neg] using
      (TauCeti.summable_neg_log_one_sub_div_absNorm_cpow ha (by rwa [ofReal_re])).neg
  have h_cont : ContinuousAt (fun t : ℝ ↦ -∑' v : FinPlace K, logFactor t v) s := by
    simpa only [logFactor, neg_tsum_log_eq] using
      (TauCeti.continuousOn_tsum_neg_log_one_sub_div_absNorm_cpow ha).continuousAt (Ioi_mem_nhds hs)
  refine ⟨?_, h_sum, h_cont⟩
  rw [eulerProd_eq_primeEulerProduct ha hs,
    TauCeti.primeEulerProduct_eq_exp ha (by rwa [ofReal_re]), ← neg_tsum_log_eq]

/-- For `‖a v‖ ≤ 1` and real `s > 1`, `New.eulerProd a s` is the exponential of minus the sum of
the logarithms of the Euler factors `1 - a v * q ^ (-s)`. -/
lemma eulerProd_eq_exp_neg_tsum_log_of_norm_le_one (ha : ∀ v : FinPlace K, ‖a v‖ ≤ 1) (hs : 1 < s) :
    eulerProd a s = exp (-∑' v : FinPlace K, Complex.log (1 + -(a v * v.q ^ (-s : ℂ)))) :=
  (eulerProd_eq_exp ha hs).1

/-- If `‖a v‖ ≤ 1` for all primes `v` of `K` and `s > 1` is real, the Euler product
`∏ v, (1 - a v * q ^ (-s))⁻¹` converges unconditionally to `New.eulerProd a s`. -/
lemma hasProd_eulerProd (ha : ∀ v : FinPlace K, ‖a v‖ ≤ 1) (hs : 1 < s) :
    HasProd (fun v : FinPlace K ↦ (1 - a v * v.q ^ (-s : ℂ))⁻¹) (eulerProd a s) := by
  rw [eulerProd_eq_primeEulerProduct ha hs]
  simpa only [div_absNorm_cpow_eq] using
    TauCeti.hasProd_primeEulerProduct ha (by rwa [ofReal_re])

/-- For `‖a v‖ ≤ 1`, a finite set `Q` of primes and `P s = ∏ w ∈ Q, (1 - a w * q_w ^ (-s))`: `P` is
analytic at the real point `1`, `P 1 ≠ 0`, and for real `s > 1` setting the coefficients at `Q` to
zero multiplies the Euler product by `P s`. -/
lemma eulerProd_erase (ha : ∀ v : FinPlace K, ‖a v‖ ≤ 1) (Q : Finset (FinPlace K)) :
    let P (s : ℂ) : ℂ := ∏ w ∈ Q, (1 - a w * w.q ^ (-s))
    AnalyticAt ℝ (P ∘ ofReal) 1 ∧
    P 1 ≠ 0 ∧
    ∀ s > (1 : ℝ), eulerProd (indicator Qᶜ a) s = eulerProd a s * P s := by
  intro P
  have h_factor_ne {t : ℝ} (ht : 1 ≤ t) (w : FinPlace K) : 1 - a w * w.q ^ (-t : ℂ) ≠ 0 := by
    simpa only [div_absNorm_cpow_eq] using
      slitPlane_ne_zero (TauCeti.one_sub_div_absNorm_cpow_mem_slitPlane (ha w) (by rwa [ofReal_re]))
  have hP_analytic : AnalyticAt ℂ P 1 := by
    fun_prop (disch := simp [IsDedekindDomain.HeightOneSpectrum.ne_bot])
  have hP_one : P 1 ≠ 0 := prod_ne_zero_iff.mpr fun w _ ↦ by simpa using h_factor_ne le_rfl w
  refine ⟨(hP_analytic.restrictScalars (𝕜' := ℂ)).comp_of_eq (ofRealCLM.analyticAt 1) (by simp),
    hP_one, fun s hs ↦ ?_⟩
  rw [eulerProd_eq_primeEulerProduct (fun v ↦ (norm_indicator_le_norm_self a v).trans (ha v)) hs,
    eulerProd_eq_primeEulerProduct ha hs]
  have h := TauCeti.primeEulerProduct_indicator_compl_mul_prod ha (by rwa [ofReal_re]) Q
  simp only [div_absNorm_cpow_eq, prod_inv_distrib] at h
  have hP_ne : P s ≠ 0 := prod_ne_zero_iff.mpr fun w _ ↦ h_factor_ne hs.le w
  rw [← h, mul_assoc, inv_mul_cancel₀ hP_ne, mul_one]

/-- If `‖a v‖ ≤ 1` for all `v` and `(s - 1) ^ l * eulerProd a s` tends to some `c ≠ 0` as real
`s ↓ 1`, with `l` a complex number, then `a` has density `l` over the primes of degree one. This
means `HasPrimeDensity a l`: the sum of `a v * q_v ^ (-s)` over the primes `v` of prime norm `q_v`
equals `l * log (1 / (s - 1))` plus a term bounded as `s ↓ 1`. (A pole of order `m` is the case
`l = m`, a zero of order `m` the case `l = -m`.) -/
lemma hasPrimeDensity_of_tendsto (ha : ∀ v : FinPlace K, ‖a v‖ ≤ 1) {l : ℂ} {c : ℂ} (hc : c ≠ 0)
    (h_lim : Tendsto (fun s : ℝ ↦ (s - 1) ^ l * eulerProd a s) (𝓝[>] 1) (𝓝 c)) :
    HasPrimeDensity a l := by
  set F : ℝ → ℂ := fun s ↦ ∑' v : FinPlace K,
    -Complex.log (1 - a v / (Ideal.absNorm v.asIdeal : ℂ) ^ (s : ℂ))
  set G : ℝ → ℂ := fun s ↦ (s - 1).log * l + F s
  have h_exp : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ), (s - 1) ^ l * eulerProd a s = exp (G s) := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    have h_ne : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (mod_cast hs.ne')
    rw [eulerProd_eq_primeEulerProduct ha hs,
      TauCeti.primeEulerProduct_eq_exp ha (by rwa [ofReal_re]),
      cpow_def_of_ne_zero h_ne, ← exp_add]
    simp [G, F, ofReal_log (sub_nonneg.mpr hs.le)]
  have hG_cont : ContinuousOn G (Ioi 1) :=
    ContinuousOn.add (by fun_prop (disch := grind))
      (TauCeti.continuousOn_tsum_neg_log_one_sub_div_absNorm_cpow ha)
  obtain ⟨C, hC⟩ := Complex.exists_tendsto_of_tendsto_exp hG_cont hc (h_lim.congr' h_exp)
  have hE : (fun s : ℝ ↦ F s - TauCeti.degreeOnePrimeSum a s) =O[𝓝[>] 1] fun _ ↦ (1 : ℝ) := by
    refine IsBigO.of_bound (5 * Module.finrank ℚ K) ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    rw [norm_one, mul_one]
    exact TauCeti.norm_tsum_neg_log_sub_degreeOnePrimeSum_le ha (by rwa [ofReal_re])
  refine hasPrimeDensity_iff_tauCeti.mpr
    (TauCeti.hasPrimeDensity_iff.mpr ⟨TauCeti.eventually_summable_indicator_div_absNorm_cpow ha, ?_⟩)
  refine ((hC.isBigO_one ℝ).sub hE).congr' (.of_forall fun s ↦ ?_) .rfl
  simp only [G, one_div, Real.log_inv]
  push_cast
  ring

open Real

/-- If `‖a v‖ ≤ 1` for all `v` and `s ≥ σ ≥ 2` are real, the Euler product with coefficients `a` is
nonzero at `s`, and the logarithm of its modulus has absolute value at most
`2 * [K : ℚ] * 2 ^ (2 - σ)`. -/
lemma eulerProd_ne_zero_and_abs_log_norm_le (ha : ∀ v : FinPlace K, ‖a v‖ ≤ 1) {σ : ℝ} (hσ : 2 ≤ σ)
    (hs : σ ≤ s) :
    eulerProd a s ≠ 0 ∧ |Real.log ‖eulerProd a s‖| ≤ 2 * finrank ℚ K * 2 ^ (2 - σ) := by
  have hs_one : 1 < s := by linarith
  rw [eulerProd_eq_primeEulerProduct ha hs_one]
  refine ⟨TauCeti.primeEulerProduct_ne_zero ha (by rwa [ofReal_re]), ?_⟩
  have h_term (v : FinPlace K) :
      ‖-Complex.log (1 - a v / (Ideal.absNorm v.asIdeal : ℂ) ^ (s : ℂ))‖ ≤
        (3 / 2 * 2 ^ (2 - σ)) * (Ideal.absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ)) := by
    have hq : (2 : ℝ) ≤ Ideal.absNorm v.asIdeal := mod_cast v.one_lt_q
    calc _ ≤ 3 / 2 * (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ) :=
          TauCeti.norm_neg_log_one_sub_div_absNorm_cpow_le (ha v) (by rw [ofReal_re]; linarith)
            (by rwa [ofReal_re])
      _ = 3 / 2 * (Ideal.absNorm v.asIdeal : ℝ) ^ (2 - σ) *
            (Ideal.absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add (by positivity)]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos two_pos hq (sub_nonpos.mpr hσ)) (by norm_num))
          (by positivity)
  have hsum2 := TauCeti.summable_absNorm_rpow_primes_of_one_lt (K := K) one_lt_two
  have hbound := tsum_of_norm_bounded (hsum2.mul_left (3 / 2 * 2 ^ (2 - σ))).hasSum h_term
  rw [tsum_mul_left] at hbound
  rw [TauCeti.primeEulerProduct_eq_exp ha (by rwa [ofReal_re]), norm_exp, Real.log_exp]
  calc _ ≤ ‖∑' v : FinPlace K,
            -Complex.log (1 - a v / (Ideal.absNorm v.asIdeal : ℂ) ^ (s : ℂ))‖ := abs_re_le_norm _
    _ ≤ 3 / 2 * 2 ^ (2 - σ) * finrank ℚ K :=
        hbound.trans (mul_le_mul_of_nonneg_left TauCeti.tsum_absNorm_rpow_neg_two_le (by positivity))
    _ ≤ 2 * finrank ℚ K * 2 ^ (2 - σ) := by
        have h1 : (0 : ℝ) ≤ finrank ℚ K * 2 ^ (2 - σ) := by positivity
        linarith

/-- Euler product: for `χ` multiplicative on the ideals of `𝓞 K` with `‖χ I‖ ≤ 1` and real `s > 1`,
the series `∑ I, χ I * N(I) ^ (-s)` converges to the Euler product with coefficients `χ v`. -/
lemma hasSum_eulerProd (χ : Ideal (𝓞 K) →* ℂ) (hχ : ∀ I : Ideal (𝓞 K), ‖χ I‖ ≤ 1) (hs : 1 < s) :
    HasSum (fun I : Ideal (𝓞 K) ↦ χ I * I.absNorm ^ (-s : ℂ))
      (eulerProd (fun v : FinPlace K ↦ χ v.asIdeal) s) := by
  classical
  let χ₀ : Ideal (𝓞 K) →*₀ ℂ :=
    { toFun := fun I ↦ if I = ⊥ then 0 else χ I
      map_zero' := by simp
      map_one' := by
        rw [ite_eq_right fun h ↦ top_ne_bot (one_eq_top.symm.trans h), map_one]
      map_mul' := fun I J ↦ by
        by_cases hI : I = ⊥ <;> by_cases hJ : J = ⊥ <;> simp [hI, hJ] }
  have hχ₀ : ∀ I : Ideal (𝓞 K), ‖χ₀ I‖ ≤ 1 := fun I ↦ by
    by_cases hI : I = ⊥ <;> simp [χ₀, hI, hχ]
  have h_tau := TauCeti.hasSum_primeEulerProduct χ₀ hχ₀ (by rwa [ofReal_re] : 1 < (s : ℂ).re)
  have h_eq : (fun v : FinPlace K ↦ χ₀ v.asIdeal) = fun v : FinPlace K ↦ χ v.asIdeal := by
    ext v; simp [χ₀, v.ne_bot]
  rw [eulerProd_eq_primeEulerProduct (fun v ↦ hχ v.asIdeal) hs, ← h_eq]
  refine (hasSum_subtype_iff_of_support_subset (s := (nonZeroDivisors (Ideal (𝓞 K)) : Set _))
    fun I hI ↦ ?_).mp (h_tau.congr_fun fun I ↦ ?_)
  · by_contra hmem
    have hbot : I = ⊥ := by
      by_contra hne
      exact hmem (mem_nonZeroDivisors_of_ne_zero hne)
    have hns : (-s : ℂ) ≠ 0 := neg_ne_zero.mpr (ofReal_ne_zero.mpr (zero_lt_one.trans hs).ne')
    exact hI (by simp [hbot, zero_cpow hns])
  · have hne : (I : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.ne_zero I.2
    simp [χ₀, hne, cpow_neg, div_eq_mul_inv]

/-- Densities are linear: if each `a i` has density `l i` over the primes of degree one, then
`∑ i, w i * a i` has density `∑ i, w i * l i`. -/
lemma HasPrimeDensity.sum {ι : Type*} [Fintype ι] {a : ι → FinPlace K → ℂ} (w : ι → ℂ) {l : ι → ℂ}
    (h : ∀ i : ι, HasPrimeDensity (a i) (l i)) :
    HasPrimeDensity (fun v : FinPlace K ↦ ∑ i : ι, w i * a i v) (∑ i : ι, w i * l i) := by
  have h_eq : (fun v : FinPlace K ↦ ∑ i : ι, w i * a i v) = ∑ i : ι, fun v ↦ w i * a i v := by
    ext v; simp
  rw [h_eq]
  exact hasPrimeDensity_iff_tauCeti.mpr
    (TauCeti.HasPrimeDensity.sum Finset.univ fun i _ ↦
      (hasPrimeDensity_iff_tauCeti.mp (h i)).const_mul (w i))

/-- Suppose `a` has density `l` and `b` has density `l'` in the Dirichlet sense of
`HasPrimeDensity`: over the primes `v` of degree one (prime norm `q_v`),
`∑ a v * q_v ^ (-s) = l * log (1 / (s - 1)) + O(1)` as `s ↓ 1`, and likewise for `b` and `l'`.
Suppose also that `Re (a v) ≤ Re (b v)` for all but finitely many primes `v` of degree one. Then
`Re l ≤ Re l'`. -/
lemma HasPrimeDensity.re_le_re (ha : HasPrimeDensity a l) (hb : HasPrimeDensity b l')
    (h_le : ∀ᶠ v : FinPlace K in cofinite, v.q.Prime → (a v).re ≤ (b v).re) :
    l.re ≤ l'.re :=
  (hasPrimeDensity_iff_tauCeti.mp ha).re_le_re (hasPrimeDensity_iff_tauCeti.mp hb) h_le

/-- For `c ∈ ℂ` the constant family `v ↦ c` has density `c` over the primes of degree one of `K`, in
the sense of `New.HasPrimeDensity`. -/
lemma hasPrimeDensity_const (c : ℂ) : HasPrimeDensity (fun _ : FinPlace K ↦ c) c :=
  hasPrimeDensity_iff_tauCeti.mpr (TauCeti.hasPrimeDensity_const c)

/-- A number field `K` has infinitely many primes of degree one, that is, finite places `w` whose
absolute norm `w.q` is a prime number. -/
lemma frequently_prime_q : ∃ᶠ w : FinPlace K in cofinite, w.q.Prime := by
  rw [Filter.Frequently, Filter.eventually_cofinite]
  simpa using TauCeti.infinite_setOf_prime_absNorm (K := K)

/-- Let `L/K` be an extension of number fields and `c ∈ ℂ`. Consider the family that sends `v` to
`c` times the number of places `w` of `L` above `v` whose residue field has the same cardinality
`q_w = q_v`, that is, those of relative residue degree one. This family has density `c` over the
primes of degree one of `K`: the sum of its values times `q_v ^ (-s)` over the `v` of prime norm is
`c * log (1 / (s - 1))` plus a term bounded as `s ↓ 1`. -/
lemma hasPrimeDensity_card_degree_one (L : Type*) [Field L] [NumberField L] [Algebra K L] (c : ℂ) :
    HasPrimeDensity (fun v : FinPlace K ↦ c * {w : FinPlace L | w.below K = v ∧ w.q = v.q}.ncard)
      c := by
  have h_below (w : FinPlace L) : w.below K = w.under (𝓞 K) := by ext x; rfl
  simp only [h_below]
  exact hasPrimeDensity_iff_tauCeti.mpr
    (TauCeti.hasPrimeDensity_mul_ncard_setOf_under_eq_and_absNorm_eq L c)

end New

end
