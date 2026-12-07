module

public import New.Reduction.Zeros.PrimeError
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Remainder
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Rate

/-!
# The prime number theorem for the remainders `R_q` (TauCeti adapter)

Delegates the Lipschitz-type bound `New.abs_primeRemainder_sub_le` and the super-logarithmic decay
`New.eventually_abs_primeRemainder_exp_le_inv_pow` to `TauCeti.OneSidedBound.Remainder` and
`TauCeti.OneSidedBound.Rate` via `New.primeRemainder_eq_tauCeti`.
-/

@[expose] public section

open Filter Real

namespace New

variable {d : ℕ} [Fact d.Prime] {q : ℕ} [NeZero q]

private lemma primeWeight_eq_lambdaKResidueClass (d : ℕ) [Fact d.Prime] (q n : ℕ) :
    TauCeti.OneSidedBound.primeWeight d q n = lambdaKResidueClass d q n := by
  simp only [TauCeti.OneSidedBound.primeWeight_def, lambdaKResidueClass,
    ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply, Set.mem_ofPred_eq,
    chiK_eq_legendreSym]
  split_ifs <;> simp

private lemma logDerivMean_eq_tauCeti (d : ℕ) [Fact d.Prime] (q : ℕ) [NeZero q] (s : ℂ) :
    logDerivMean d q s = TauCeti.OneSidedBound.logDerivMean d q s := by
  simp only [logDerivMean, TauCeti.OneSidedBound.logDerivMean_def,
    TauCeti.OneSidedBound.quadraticTwist_eq_legendreTwist, entireL_eq]

/-- RH's `New.primeRemainder` agrees identically with `TauCeti.OneSidedBound.primeRemainder`. -/
lemma primeRemainder_eq_tauCeti (d : ℕ) [Fact d.Prime] (q : ℕ) [NeZero q] (y : ℝ) :
    primeRemainder d q y = TauCeti.OneSidedBound.primeRemainder d q y := by
  simp only [primeRemainder, lambdaKSum, TauCeti.OneSidedBound.primeRemainder_def,
    logDerivMean_eq_tauCeti, primeWeight_eq_lambdaKResidueClass, pow_zero, mul_one, div_one,
    pow_one, Finset.sum_div, ← Finset.sum_sub_distrib]
  congr 2
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1)
  rw [div_mul_cancel₀ _ hn₀]
  ring

/-- For `1 ≤ y ≤ z`, the change in the weighted prime remainder is at most `13 (z - y) / y`. -/
lemma abs_primeRemainder_sub_le {y z : ℝ} (hy : 1 ≤ y) (hyz : y ≤ z) :
    |primeRemainder d q z - primeRemainder d q y| ≤ 13 * ((z - y) / y) := by
  rw [primeRemainder_eq_tauCeti, primeRemainder_eq_tauCeti, ← mul_div_assoc]
  exact TauCeti.OneSidedBound.abs_primeRemainder_sub_le d q (zero_lt_one.trans_le hy) hyz

/-- **Prime number theorem** in the class `1` mod `q`, with weights `λ(n) = Λ(n) (1 - (n/d))`. Let
`d` be an odd prime and `q` prime to `d`. For every natural number `B`, the remainder `R_q(exp v)`
satisfies `|R_q(exp v)| ≤ 1 / v ^ B` for all sufficiently large `v`. -/
theorem eventually_abs_primeRemainder_exp_le_inv_pow (hd : d ≠ 2) (h_cop : q.Coprime d) (B : ℕ) :
    ∀ᶠ v : ℝ in atTop, |primeRemainder d q (rexp v)| ≤ 1 / v ^ B := by
  filter_upwards [tendsto_exp_atTop.eventually
      (TauCeti.OneSidedBound.eventually_abs_primeRemainder_le_log_rpow d q hd h_cop B),
    eventually_gt_atTop (0 : ℝ)] with v hv hv_pos
  rw [primeRemainder_eq_tauCeti]
  simpa [Real.log_exp, Real.rpow_neg hv_pos.le, Real.rpow_natCast, one_div] using hv

end New
