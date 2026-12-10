module

public import Mathlib  -- ambient instance context the RH statements were written against; the discharge itself uses only the TauCeti imports below
public import TauCeti.Data.Nat.Prime.Basic
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Entire
public import TauCeti.NumberTheory.DirichletCharacter.Quadratic.LegendreTwist
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.ZeroFreeRegion
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogarithmicWindows.PolynomialModulus
public import TauCeti.Analysis.LaplaceTransform.QuantitativeTauberian
public import TauCeti.MeasureTheory.Integral.Exp.Complex
public import TauCeti.NumberTheory.LSeries.Quadratic.ZeroFreePrime
public import TauCeti.Analysis.Contour.Residue.SimplePole
public import TauCeti.Analysis.LaplaceTransform.Basic
public import TauCeti.Analysis.Convex.Lipschitz
public import TauCeti.Analysis.LaplaceTransform.Meromorphic

/-!
# Tier-1 binding: the `Lib/Analytic` surface, discharged from TauCeti

For every declaration in the pillar's exported surface (14 items), this
file restates the declaration with its exact original signature and
discharges it from TauCeti at the branch's pin
(`1fb0789b2d6f20cffded6f99a9f4739c45dbb791`). Derived from
`src/Lib/Analytic/Adapter.lean` (the Tier-2 adapter). The RH-tree imports
are dropped; the RH-side base definition `New.entireL` is restated
verbatim below (source:
`src/Lib/General/NumberTheory/ImaginaryQuadraticField.lean`), marked
`noncomputable` as in its original `noncomputable section`. Stand-up
adjustments versus the adapter's import set (Phase 0, 2026-12-05):
Mathlib is imported wholesale for the ambient instance context the RH
statements were written against, and two TauCeti modules are added -
`TauCeti.Data.Nat.Prime.Basic` (home of `Nat.Primes.instFactPrime`,
without which the `legendreTwist` surface statement does not elaborate
outside the RH tree) and
`TauCeti.NumberTheory.DirichletCharacter.Quadratic.LegendreTwist`.

Carried RH-side content (gap-list items, NOT discharged from TauCeti):
`IsPolar` and `isPolar_of_tendsto` (retained; no counterpart at this pin),
`norm_sum_dirichletCharacter_sub_one_div_totient_le` (ported; no
counterpart), and the helper `abs_sub_le_of_unit_steps` (ported).
Everything else is proved from TauCeti counterparts; see TEST-REFACTOR.md
for the per-item verdicts.
-/

open ArithmeticFunction Filter MeasureTheory Set Topology

@[expose] public section

namespace New

/-- Restated verbatim from the RH tree
(`Lib/General/NumberTheory/ImaginaryQuadraticField.lean`): the entire
function equal to L(s, χ) if χ is not principal, and to the continuation
of (s − 1)L(s, χ) if χ is principal. In the original it sits under
`variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)`; the binders
are spelled out here. -/
noncomputable def entireL {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : ℂ → ℂ :=
  if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ N else χ.LFunction


/-- Keystone: RH's `entireL` is TauCeti's `entireLFunction` (definitionally
identical bodies: `if χ = 1 then LFunctionTrivChar₁ N else χ.LFunction`). -/
theorem entireL_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    New.entireL χ = χ.entireLFunction := by
  by_cases hχ : χ = 1
  · subst hχ
    rw [DirichletCharacter.entireLFunction_one, New.entireL, if_pos rfl]
  · rw [DirichletCharacter.entireLFunction_of_ne_one hχ, New.entireL, if_neg hχ]

/-- The transform `∫₀^∞ E(v) e^{(1-s)v} dv`, the Laplace transform of `E(v) e^v`, converges
absolutely for `re s > 2` and continues from there to a function `Φ` meromorphic on `re s > 0`
whose poles there are at most simple (order at least `-1`); for `re ρ > 0`, `r ρ` is the residue at
`ρ`, which is the trailing coefficient at a pole and `0` where there is no pole. For `E(v) = R(e^v)`
the transform is `∫₁^∞ R(y) y^{-s} dy`. -/
def IsPolar (E : ℝ → ℝ) (r : ℂ → ℂ) : Prop :=
  ∃ Φ : ℂ → ℂ, MeromorphicOn Φ {s | 0 < s.re} ∧
    -- (a) `Φ` is the transform of `E` far to the right
    (∀ s : ℂ, 2 < s.re → TauCeti.HasLaplace (fun v ↦ ((E v * Real.exp v : ℝ) : ℂ)) s (Φ s)) ∧
    -- (b) at most simple poles in `re ρ > 0`, with residues `r ρ`
    ∀ ρ : ℂ, 0 < ρ.re → -1 ≤ meromorphicOrderAt Φ ρ ∧
      r ρ = if meromorphicOrderAt Φ ρ < 0 then meromorphicTrailingCoeffAt Φ ρ else 0

/-- Let `Φ` be meromorphic on `re s > 0`. If its value at `s` is the Laplace transform of `E`
at `s - 1` for `re s > 2`, and `(z - ρ) Φ(z) → r ρ` at every `ρ` with positive real part, then
`IsPolar E r`. The transform hypothesis includes absolute convergence. -/
lemma isPolar_of_tendsto {E : ℝ → ℝ} {r Φ : ℂ → ℂ} (hΦ : MeromorphicOn Φ {s | 0 < s.re})
    (h_transform : ∀ s : ℂ, 2 < s.re →
      TauCeti.HasLaplace (fun v : ℝ ↦ (E v : ℂ)) (s - 1) (Φ s))
    (hΦ_res : ∀ ρ : ℂ, 0 < ρ.re → Tendsto (fun z ↦ (z - ρ) * Φ z) (𝓝[≠] ρ) (𝓝 (r ρ))) :
    IsPolar E r := by
  refine ⟨Φ, hΦ, fun s hs ↦ ?_, fun ρ hρ ↦ ?_⟩
  · convert (h_transform s hs).cexp_mul_smul (s := s) (w := 1) using 1
    funext v
    simp only [one_mul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_exp]
    exact mul_comm _ _
  -- Tau Ceti's residue API: the limit bounds the order below by `-1` and is the residue.
  have h_order : -1 ≤ meromorphicOrderAt Φ ρ :=
    TauCeti.Contour.neg_one_le_meromorphicOrderAt_of_tendsto_sub_mul (hΦ_res ρ hρ)
  have h_res := TauCeti.Contour.residue_eq_of_tendsto_sub_mul (hΦ ρ hρ) (hΦ_res ρ hρ)
  refine ⟨h_order, ?_⟩
  rw [← h_res]
  split_ifs with h_neg
  · -- A pole of order at least `-1` is simple, and there the residue is the trailing coefficient.
    have h_cover : (-1 : WithTop ℤ) ⋖ 0 := WithTop.coe_covBy_coe.2 (Order.covBy_succ (-1 : ℤ))
    have h_one : meromorphicOrderAt Φ ρ = (-1 : ℤ) := (h_cover.le_of_lt h_neg).antisymm h_order
    exact TauCeti.Contour.residue_eq_meromorphicTrailingCoeffAt_of_order_eq_neg_one h_one
  · exact TauCeti.Contour.residue_eq_zero_of_meromorphicOrderAt_nonneg (hΦ ρ hρ) (not_lt.1 h_neg)

/-- **No pole to the right of `β`**, by Landau's lemma and the sign of the residues at real points.
Suppose `IsPolar E r`: the transform `∫₀^∞ E(v) e^{(1-s)v} dv` converges for `re s > 2` and has a
meromorphic continuation to `re s > 0` with at most simple poles of residue `r ρ` there. Let
`β > 0`. If `E(v) ≤ A e^{(β-1)v}` for all large `v` and the residues at real points right of `β`
have real part `≥ 0`, then there is no pole in `re s > β`, that is, `r ρ = 0`.
(Wrapper over TauCeti's `hasLaplace_toMeromorphicNFOn_of_ae_le_exp`, ported from
`Lib/Analytic/Landau.lean`.) -/
lemma IsPolar.landau {E : ℝ → ℝ} {r : ℂ → ℂ} (h : IsPolar E r) {A β : ℝ} (hβ : 0 < β)
    (hr : ∀ x : ℝ, β < x → 0 ≤ (r x).re)
    (hE_le : ∀ᶠ v : ℝ in atTop, E v ≤ A * Real.exp ((β - 1) * v))
    {ρ : ℂ} (hρ : β < ρ.re) :
    r ρ = 0 := by
  -- `Φ` is the Laplace transform of `g(v) = E(v) e^v`, and `g(v) ≤ A e^{βv}` for large `v`.
  obtain ⟨Φ, hΦ, hL, h_res⟩ := h
  obtain ⟨u₀, hu₀⟩ := hE_le.exists_forall_of_atTop
  have hg : ∀ᵐ u ∂volume.restrict (Ioi u₀), E u * Real.exp u ≤ A * Real.exp (β * u) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : u₀ < u) ↦
      calc E u * Real.exp u ≤ A * Real.exp ((β - 1) * u) * Real.exp u := by grw [hu₀ u hu.le]
        _ = A * Real.exp (β * u) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
  have h_sign (x : ℝ) (hx : x ∈ Ioc β 2) (h_neg : meromorphicOrderAt Φ x < 0) :
      0 ≤ (meromorphicTrailingCoeffAt Φ x).re := by
    simpa [(h_res x (hβ.trans hx.1)).2, h_neg] using hr x hx.1
  obtain ⟨h_order, -⟩ := TauCeti.hasLaplace_toMeromorphicNFOn_of_ae_le_exp hg
    (fun z (hz : β < z.re) ↦ hΦ z (hβ.trans hz)) hL h_sign
  simp [(h_res ρ (hβ.trans hρ)).2, not_lt.2 (h_order ρ hρ)]

theorem tendsto_sub_mul_logDeriv_entireL_analyticOrderNatAt {N : ℕ}
    (χ : DirichletCharacter ℂ N) [NeZero N] (s : ℂ) :
    Tendsto (fun z : ℂ ↦ (z - s) * logDeriv (New.entireL χ) z) (𝓝[≠] s)
      (𝓝 (analyticOrderNatAt (New.entireL χ) s : ℂ)) := by
  rw [entireL_eq]
  exact χ.tendsto_sub_mul_logDeriv_entireLFunction s

@[fun_prop]
theorem analyticAt_entireL {N : ℕ} (χ : DirichletCharacter ℂ N) [NeZero N] (s : ℂ) :
    AnalyticAt ℂ (New.entireL χ) s := by
  rw [entireL_eq]
  exact χ.analyticAt_entireLFunction s

theorem LSeriesHasSum_mul_vonMangoldt {N : ℕ} (χ : DirichletCharacter ℂ N) [NeZero N] {s : ℂ}
    (hs : 1 < s.re) : LSeriesHasSum (fun n : ℕ ↦ χ n * Λ n) s
      ((if χ = 1 then 1 else 0) / (s - 1) - logDeriv (New.entireL χ) s) := by
  have h := χ.LSeriesHasSum_twist_vonMangoldt hs
  rw [← entireL_eq] at h
  have hite : (@ite ℂ (χ = 1) (Classical.propDecidable (χ = 1)) 1 0)
      = (if χ = 1 then (1 : ℂ) else 0) := by
    by_cases hχ : χ = 1
    · rw [if_pos hχ, if_pos hχ]
    · rw [if_neg hχ, if_neg hχ]
  rw [hite] at h
  exact h

theorem eventually_norm_logDeriv_entireL_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    ∀ᶠ l : ℝ in atTop, ∀ s : ℂ, 1 - 1 / l ^ 25 ≤ s.re → ‖s‖ ≤ Real.exp l →
      New.entireL χ s ≠ 0 ∧ ‖logDeriv (New.entireL χ) s‖ ≤ 2 * l ^ 25 := by
  have h := χ.eventually_entireLFunction_ne_zero_and_norm_logDeriv_le
  simpa only [← entireL_eq] using h

theorem exists_prime_modEq_one_log_mem (M A : ℕ) [NeZero M] :
    ∀ᶠ W : ℝ in atTop, ∀ k : ℕ, 1 < k → (M : ℝ) ^ k ≤ W ^ A → ∀ U : ℝ, U ∈ Set.Icc W (W ^ A) →
      ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD M ^ k] ∧ Real.log p ∈ Set.Icc U (U + W) := by
  filter_upwards [TauCeti.LSeries.eventually_exists_prime_log_mem_Icc A,
    eventually_ge_atTop 0] with W hW hW0 k _ hk U hU
  haveI : NeZero (M ^ k) := ⟨pow_ne_zero k (NeZero.ne M)⟩
  obtain ⟨p, hp, hp1, hlog⟩ := hW (q := M ^ k) (by simpa using hk) U ⟨hW0.trans hU.1, hU.2⟩
    (1 : (ZMod (M ^ k))ˣ)
  refine ⟨p, hp, ?_, hlog⟩
  have hp1' : (p : ZMod (M ^ k)) = ((1 : ℕ) : ZMod (M ^ k)) := by
    rw [Nat.cast_one]
    exact hp1.trans (by simp)
  exact (ZMod.natCast_eq_natCast_iff p 1 (M ^ k)).mp hp1'

theorem entireL_ne_zero {N : ℕ} (χ : DirichletCharacter ℂ N) [NeZero N] {s : ℂ}
    (hs : 1 ≤ s.re) : New.entireL χ s ≠ 0 := by
  rw [entireL_eq]
  exact χ.entireLFunction_ne_zero_of_one_le_re hs

/-- If `|R v - R u| ≤ L (v - u)` for all steps `0 ≤ u ≤ v ≤ u + 1`, then `R` is Lipschitz with
constant `L` on `[0, ∞)`. (Ported from the pillar's Tauberian file: adapter-internal helper
for `eventually_abs_le_inv_pow_of_transform`.) -/
lemma abs_sub_le_of_unit_steps {R : ℝ → ℝ} {L : ℝ}
    (h_step_le : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ u + 1 → |R v - R u| ≤ L * (v - u)) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) : |R v - R u| ≤ L * |v - u| := by
  have hL : 0 ≤ L := by
    simpa using (abs_nonneg _).trans (h_step_le 0 1 le_rfl zero_le_one (by simp))
  have h_lip : LipschitzOnWith (NNReal.mk L hL) R (Ici (0 : ℝ)) := by
    refine (convex_Ici _).lipschitzOnWith_of_locally_dist_le fun x hx ↦ ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x zero_lt_one),
      self_mem_nhdsWithin] with y hy hy0
    simp only [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_mk]
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact h_step_le x y hx hxy (by linarith [hy.2])
    · rw [abs_sub_comm (R y), abs_sub_comm y, abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact h_step_le y x hy0 hyx (by linarith [hy.1])
  simpa only [Real.dist_eq, NNReal.coe_mk] using h_lip.dist_le_mul v hv u hu

theorem eventually_abs_le_inv_pow_of_transform {R : ℝ → ℝ} {F : ℂ → ℂ} {L : ℝ}
    (hR : Measurable R)
    (h_lip : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ u + 1 → |R v - R u| ≤ L * (v - u))
    (h_transform : ∀ s : ℂ, 2 < s.re →
      (F s - F 1) / (s - 1) = ∫ v in Set.Ioi (0 : ℝ), R v * Complex.exp ((1 - s) * v)) {A : ℕ}
    (hF : ∀ᶠ l : ℝ in atTop, ∀ s : ℂ, 1 - 1 / l ^ A ≤ s.re → ‖s‖ ≤ Real.exp l →
      DifferentiableAt ℂ F s ∧ ‖F s‖ ≤ l ^ A) (B : ℕ) :
    ∀ᶠ u : ℝ in atTop, |R u| ≤ 1 / u ^ B := by
  have hL : 0 ≤ L := by
    simpa using (abs_nonneg _).trans (h_lip 0 1 le_rfl zero_le_one (by simp))
  have hLip : LipschitzOnWith ⟨L, hL⟩ (fun v : ℝ ↦ (R v : ℂ)) (Set.Ioi (0 : ℝ)) :=
    lipschitzOnWith_iff_dist_le_mul.mpr (fun x hx y hy ↦ by
      simp only [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        Real.dist_eq]
      exact abs_sub_le_of_unit_steps h_lip hy.le hx.le)
  have hLint : ∀ s : ℂ, 2 < s.re → (F s - F 1) / (s - 1) =
      ∫ v in Set.Ioi (0 : ℝ), Complex.exp (-(s - 1) * v) • (R v : ℂ) := by
    intro s hs
    rw [h_transform s hs]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    simp only [smul_eq_mul, neg_sub, mul_comm]
  have hshift (z : ℂ) (hz : 1 < z.re) :
      TauCeti.HasLaplace (fun v : ℝ ↦ (R v : ℂ)) z (dslope F 1 (1 + z)) := by
    have hz' : 2 < (1 + z).re := by rw [Complex.add_re, Complex.one_re]; linarith
    have hne : 1 + z ≠ 1 := fun h ↦ by simp [h] at hz'
    refine TauCeti.HasLaplace.intro (hLip.integrableOn_cexp_smul (zero_lt_one.trans hz)) ?_
    rw [dslope_of_ne F hne, slope_def_field]
    simpa only [add_sub_cancel_left] using (hLint (1 + z) hz').symm
  have h := TauCeti.eventually_norm_le_inv_pow_of_hasLaplace_dslope hLip hshift hF B
  filter_upwards [h] with u hu
  simpa only [one_div, Complex.norm_real, Real.norm_eq_abs] using hu

/-- If the summands indexed by the characters modulo `q` have norm at most `C`, then subtracting
`1` from their sum and dividing by `q.totient` gives norm at most `C + 1`. (Ported: no TauCeti
counterpart at the pin; the proof uses only Mathlib.) -/
lemma norm_sum_dirichletCharacter_sub_one_div_totient_le {q : ℕ} [NeZero q]
    {f : DirichletCharacter ℂ q → ℂ} {C : ℝ} (hf : ∀ χ, ‖f χ‖ ≤ C) :
    ‖((∑ χ, f χ) - 1) / (q.totient : ℂ)‖ ≤ C + 1 := by
  have h_card : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have h_mean : ‖(∑ χ, f χ) / (q.totient : ℂ)‖ ≤ C := by
    rw [← h_card, ← Fintype.expect_eq_sum_div_card]
    exact (RCLike.norm_expect_le (K := ℂ)).trans
      (Finset.expect_le ⟨1, Finset.mem_univ _⟩ fun χ _ ↦ hf χ)
  have hφ : (1 : ℝ) ≤ q.totient := mod_cast Nat.totient_pos.2 (NeZero.pos q)
  rw [sub_div]
  refine norm_sub_le_of_le h_mean ?_
  simpa only [norm_div, norm_one, Complex.norm_natCast] using div_le_self zero_le_one hφ

theorem entireL_ne_zero_iff {N : ℕ} (χ : DirichletCharacter ℂ N) [NeZero N] {s : ℂ}
    (hs : s ≠ 1) : New.entireL χ s ≠ 0 ↔ χ.LFunction s ≠ 0 := by
  rw [entireL_eq]
  by_cases hχ : χ = 1
  · subst hχ
    rw [DirichletCharacter.entireLFunction_one, DirichletCharacter.LFunctionTrivChar₁,
      Function.update_of_ne hs, mul_ne_zero_iff]
    exact and_iff_right (sub_ne_zero.2 hs)
  · rw [DirichletCharacter.entireLFunction_of_ne_one hχ]

theorem analyticOrderNatAt_entireL_eq_zero_iff {N : ℕ} (χ : DirichletCharacter ℂ N) [NeZero N]
    (s : ℂ) : analyticOrderNatAt (New.entireL χ) s = 0 ↔ New.entireL χ s ≠ 0 := by
  have h1 : AnalyticAt ℂ (New.entireL χ) s := by
    rw [entireL_eq]
    exact χ.analyticAt_entireLFunction s
  have h2 : analyticOrderAt (New.entireL χ) s ≠ ⊤ := by
    rw [entireL_eq]
    exact χ.analyticOrderAt_entireLFunction_ne_top s
  rw [← h1.analyticOrderAt_eq_zero, ← Nat.cast_analyticOrderNatAt h2, Nat.cast_eq_zero]

theorem exists_entireL_legendreTwist_ne_zero {N : ℕ} [NeZero N] {β : ℝ} (H : ℝ) {a : ZMod N}
    (hβ : 1 / 2 < β) (ha : IsUnit a)
    (h_class : ∀ d : Nat.Primes, ((d : ℕ) : ZMod N) = a → (d : ℕ) % 8 = 7 ∧ N.Coprime d) :
    ∃ d : Nat.Primes, ((d : ℕ) : ZMod N) = a ∧ ∀ (ξ : DirichletCharacter ℂ N) (s : ℂ),
      β ≤ s.re → |s.im| ≤ H → New.entireL (ξ.legendreTwist d) s ≠ 0 := by
  obtain ⟨d, -, hd, hda, -, hne⟩ :=
    TauCeti.exists_prime_entireLFunction_legendreTwist_ne_zero (q := N) ha
      (fun {d} hdprime hda ↦ (h_class ⟨d, hdprime⟩ hda).1) hβ H 0
  refine ⟨⟨d, hd⟩, hda, fun ξ s hs him ↦ ?_⟩
  haveI : Fact d.Prime := ⟨hd⟩
  have h := hne ξ s hs him
  rwa [← entireL_eq] at h

end New
