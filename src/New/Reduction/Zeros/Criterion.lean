module

public import New.Reduction.Zeros.PrimeError
import New.Reduction.Zeros.PrimeNumberTheorem
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Nonvanishing

/-!
# The one-sided criterion for a zero-free half-plane (TauCeti adapter)

Delegates `New.LFunction_ne_zero_of_primeRemainder_le` to
`TauCeti.OneSidedBound.LFunction_ne_zero_of_eventually_primeRemainder_le` via
`New.primeRemainder_eq_tauCeti`.
-/

@[expose] public section

open Filter Nat

/-- **One-sided criterion.** Let `q₀` be a positive multiple of `8`, let `d₀ ≡ 7` mod `8` be prime
to `q₀`, and let `β > 1/2`. Suppose that for each prime `d ≡ d₀` mod `q₀` the remainder
`primeRemainder d q₀ x = ∑_{n ≤ x} λ(n) (1/n - 1/x) - log x / φ(q₀) - c` is at most
`A * x ^ (β - 1)` for some `A` and all large `x`. Here `λ(n) = Λ(n) (1 - (n/d))` for `n ≡ 1` mod
`q₀` and `0` otherwise, and `c` is the constant for which the remainder tends to `0`. Then
`L(ρ, ψ) ≠ 0` for every character `ψ` modulo `q₀` and every `ρ ≠ 1` with `re ρ > β`. -/
theorem New.LFunction_ne_zero_of_primeRemainder_le {q₀ : ℕ} [NeZero q₀] (hq₀ : 8 ∣ q₀) {d₀ : ℕ}
    (hd₀_mod : d₀ % 8 = 7) (hd₀_cop : d₀.Coprime q₀) {β : ℝ} (hβ : 1 / 2 < β)
    (h_bound : ∀ d : Primes, (d : ℕ) ≡ d₀ [MOD q₀] →
      ∃ A : ℝ, ∀ᶠ x : ℝ in atTop, primeRemainder d q₀ x ≤ A * x ^ (β - 1))
    (ψ : DirichletCharacter ℂ q₀) {ρ : ℂ} (hρ_ne : ρ ≠ 1) (hρ_re : β < ρ.re) :
    ψ.LFunction ρ ≠ 0 := by
  refine TauCeti.OneSidedBound.LFunction_ne_zero_of_eventually_primeRemainder_le
    ((ZMod.isUnit_iff_coprime d₀ q₀).2 hd₀_cop) (fun d _ hd ↦ ?_) ψ hβ hρ_re (Or.inl hρ_ne)
    (fun d _ hd ↦ ?_)
  · exact Eq.trans (((ZMod.natCast_eq_natCast_iff d d₀ q₀).1 hd).of_dvd hq₀) hd₀_mod
  · obtain ⟨A, hA⟩ := h_bound ⟨d, Fact.out⟩ ((ZMod.natCast_eq_natCast_iff d d₀ q₀).1 hd)
    exact ⟨A, hA.mono fun x hx ↦ by rwa [← primeRemainder_eq_tauCeti]⟩
