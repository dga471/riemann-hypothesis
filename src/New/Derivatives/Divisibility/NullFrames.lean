module

public import Lib.General.Algebra.AdicCompletion
import TauCeti.NumberTheory.ThetaLift.Direction.NormBudget

/-!
# The change of directions

This file gives matrices over the integers of `ℂ_p`, one for each place and height, that change
given directions. For a divisor `π` of `p`, the pairings `∑ β_a ^ p ^ e * β'_a` of new directions at
a place and at its partner become divisible by `π`, apart from the exempt pairs of heights, which
involve a marked place. The valuations of the determinants, one for each column, add up to at most
the deduction: `v(π)` times the sum of the numbers `New.deductionTerm`.

Delegated to `TauCeti.NumberTheory.ThetaLift.Direction.NormBudget`.

## Main definitions and results

* `New.deductionTerm`: the term of the deduction for a place, a partner and an exponent `e`.
* `New.IsExemptPair`: which pairs of heights are exempt for a set of marked places.
* `New.newDirection`, `New.exists_newDirection_dvd`: integral changes of direction at each place
  and height that make the pairings that are not exempt divisible by `π`, and whose determinants
  cost at most the deduction.

Notions from other files:
* `New.valRingCp p`: the integers of `ℂ_p`.
-/

@[expose] public section

section NullFrames

open Finset Matrix
open scoped NNReal

/-- The term of the deduction, in units of `v(π)`, for a place `σ`, a partner `σ'` and an exponent
`e`, when `κ σ h` is the number of columns of height `h` at `σ`, counted only for `h < n'`, and
`ev` is the set of marked places. Let `t σ` be the number of columns of height one (`0` if `σ` is
marked), `r σ` the number of columns of height other than one, and `B σ` the sum of their heights,
that is, their number of boxes. The term is the real number
`min (t σ / p ^ e) (r σ' + t σ') + r σ / p ^ e + min (B σ / p ^ e) (B σ')`. -/
noncomputable def New.deductionTerm {Φ : Type*} [DecidableEq Φ] (p : ℕ) (κ : Φ → ℕ → ℕ) (n' : ℕ)
    (ev : Finset Φ) (σ σ' : Φ) (e : ℕ) : ℝ :=
  let t (σ : Φ) : ℕ := ∑ h ∈ range n', if h = 1 ∧ σ ∉ ev then κ σ h else 0
  let r (σ : Φ) : ℕ := ∑ h ∈ range n', if h = 1 then 0 else κ σ h
  let B (σ : Φ) : ℕ := ∑ h ∈ range n', h * if h = 1 then 0 else κ σ h
  min (t σ / p ^ e : ℝ) (r σ' + t σ') + r σ / p ^ e + min (B σ / p ^ e : ℝ) (B σ')

/-- The pair of heights `h` at the place `σ` and `h'` at the place `σ'` is exempt for the set `ev`
of marked places: `h = 1`, and either `σ` is marked or `h' = 1` and `σ'` is marked. -/
def New.IsExemptPair {Φ : Type*} (ev : Finset Φ) (σ σ' : Φ) (h h' : ℕ) : Prop :=
  h = 1 ∧ (σ ∈ ev ∨ h' = 1 ∧ σ' ∈ ev)

/-- Coordinate `a` of the new direction `k` for the place `τ` and the height `h`: the combination
`∑ k' : Fin h, g τ h k k' * y τ a k'` of the given directions `y τ · k'`. -/
def New.newDirection {Φ n R : Type} [Semiring R] (g : Φ → ∀ h : ℕ, Matrix (Fin h) (Fin h) R)
    (y : Φ → n → ℕ → R) (τ : Φ) (h : ℕ) (k : Fin h) (a : n) : R :=
  g τ h k ⬝ᵥ fun k' : Fin h ↦ y τ a k'

/-- **Changing the directions.** Let `π` divide `p` in the integers `valRingCp p` of `ℂ_p`, and let
`y τ a k'` be coordinate `a` of direction `k'` at the place `τ`. There are square matrices `g τ h`,
one for each place and height, such that the new directions `newDirection g y τ h k a = ∑ k' : Fin
h, g τ h k k' * y τ a k'` have two properties. First, for `e ∈ S`, the pairing
`∑ a, β a ^ p ^ e * β' a` of a new direction `β` of height `h` at `τ` with a new direction `β'` of
height `h'` at the partner `pr e τ` is divisible by `π`, unless the pair of heights is exempt.
Second, the determinants of the `g τ h`, one for each of the `κ τ h` columns of height `h < N`, have
total valuation at most `v(π)` times the sum of `deductionTerm` over `e ∈ S` and places `τ`. -/
lemma New.exists_newDirection_dvd {p : ℕ} [Fact p.Prime] {Φ n : Type} [Fintype Φ] [DecidableEq Φ]
    [Fintype n] {π : valRingCp p} (hπ : π ∣ p) (pr : ℕ → Φ → Φ) (S : Finset ℕ) (N : ℕ)
    (κ : Φ → ℕ → ℕ) (marked : Finset Φ) (y : Φ → n → ℕ → valRingCp p) :
    ∃ g : Φ → ∀ h : ℕ, Matrix (Fin h) (Fin h) (valRingCp p),
      (∀ e ∈ S, ∀ (τ : Φ) (h : ℕ) (k : Fin h) (h' : ℕ) (k' : Fin h'),
        ¬IsExemptPair marked τ (pr e τ) h h' →
          π ∣ ∑ a : n, newDirection g y τ h k a ^ p ^ e * newDirection g y (pr e τ) h' k' a) ∧
      ‖(π : ℂ_[p])‖ ^ ∑ e ∈ S, ∑ τ : Φ, deductionTerm p κ N marked τ (pr e τ) e ≤
        ∏ τ : Φ, ∏ h : Fin N, ‖((g τ h).det : ℂ_[p])‖ ^ κ τ h := by
  let v : Valuation ℂ_[p] ℝ≥0 := NormedField.valuation
  let e : valRingCp p ≃+* v.valuationSubring :=
    { toFun := fun x ↦ ⟨x.1, (v.mem_valuationSubring_iff x.1).mpr x.2⟩
      invFun := fun x ↦ ⟨x.1, (v.mem_valuationSubring_iff x.1).mp x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let ι := { h : Fin N // h.val ≠ 1 }
  let height : ι → ℕ := fun i ↦ i.1.val
  let a : Φ → Option ι → ℕ := fun τ o ↦
    match o with
    | none => if 1 < N then κ τ 1 else 0
    | some i => κ τ i.1.val
  let mark : Φ → Bool := fun τ ↦ decide (τ ∈ marked)
  let Y (τ : Φ) (o : Option ι) :
      (Fin (o.elim 1 height) → v.valuationSubring) →ₗ[v.valuationSubring]
        (n → v.valuationSubring) :=
    { toFun := fun u j ↦ u ⬝ᵥ fun k ↦ e (y τ j k)
      map_add' := fun _ _ ↦ funext fun _ ↦ add_dotProduct ..
      map_smul' := fun _ _ ↦ funext fun _ ↦ smul_dotProduct .. }
  obtain ⟨g_tc, hg_dvd, hg_budget⟩ :=
    Valuation.exists_direction_matrices_with_frobenius_norm_budget v (Fact.out : p.Prime)
      (by simpa using map_dvd e hπ) S pr mark a Y
  let g (τ : Φ) (h : ℕ) : Matrix (Fin h) (Fin h) (valRingCp p) :=
    if hN : h < N then
      if h1 : h = 1 then
        h1 ▸ (g_tc τ none).map e.symm
      else
        (g_tc τ (some ⟨⟨h, hN⟩, h1⟩)).map e.symm
    else
      π • (1 : Matrix (Fin h) (Fin h) (valRingCp p))
  have h_dir_ge (τ : Φ) (h : ℕ) (hN : ¬ h < N) (k : Fin h) (j : n) :
      π ∣ newDirection g y τ h k j := by
    have hmul : newDirection g y τ h k j = π * y τ j k := by
      simp [newDirection, g, hN, dotProduct, Matrix.smul_apply, Matrix.one_apply]
    exact hmul ▸ dvd_mul_right π _
  have hY (τ : Φ) (o : Option ι) (u : Fin (o.elim 1 height) → v.valuationSubring) (j : n) :
      Y τ o u j = u ⬝ᵥ fun k ↦ e (y τ j k) := rfl
  have h_dir_lt (τ : Φ) (h : ℕ) (hN : h < N) (k : Fin h) (j : n) :
      ∀ (o : Option ι) (ho : h = o.elim 1 height)
        (hmatch : (h1 : h = 1) → o = none)
        (hmatch' : (h1 : h ≠ 1) → o = some ⟨⟨h, hN⟩, h1⟩),
      e (newDirection g y τ h k j) = Y τ o (g_tc τ o (ho ▸ k)) j := by
    intro o ho hmatch hmatch'
    by_cases h1 : h = 1
    · subst h1
      obtain rfl : o = none := hmatch rfl
      rw [hY, newDirection, dotProduct, dotProduct, map_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [g, hN, ↓reduceDIte, map_mul]
      rfl
    · obtain rfl : o = some ⟨⟨h, hN⟩, h1⟩ := hmatch' h1
      rw [hY, newDirection, dotProduct, dotProduct, map_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [g, hN, h1, ↓reduceDIte, map_mul]
      rfl
  refine ⟨g, ?_, ?_⟩
  · intro exp hexp τ h k h' k' hne
    by_cases hN : h < N
    · by_cases hN' : h' < N
      · let o : Option ι := if h1 : h = 1 then none else some ⟨⟨h, hN⟩, h1⟩
        let o' : Option ι := if h1' : h' = 1 then none else some ⟨⟨h', hN'⟩, h1'⟩
        have ho : h = o.elim 1 height := by dsimp only [o, height]; split_ifs <;> simp [*]
        have ho' : h' = o'.elim 1 height := by dsimp only [o', height]; split_ifs <;> simp [*]
        have hne_tc : ¬ TauCeti.DirectionPairExempt (mark τ) (mark (pr exp τ)) o o' := by
          intro hex
          apply hne
          rw [TauCeti.directionPairExempt_def] at hex
          have h1 : h = 1 := by
            by_contra h1
            simp [o, h1] at hex
          have h1' : o' = none → h' = 1 := by
            intro h'0
            by_contra h1'
            simp [o', h1'] at h'0
          rcases hex.2 with hm | ⟨ho'0, hm'⟩
          · exact ⟨h1, Or.inl (of_decide_eq_true hm)⟩
          · exact ⟨h1, Or.inr ⟨h1' ho'0, of_decide_eq_true hm'⟩⟩
        have hdvd := hg_dvd exp hexp τ o o' hne_tc (ho ▸ k) (ho' ▸ k')
        have heq : ((fun u ↦ (Y τ o (g_tc τ o (ho ▸ k)) u) ^ p ^ exp) ⬝ᵥ
              Y (pr exp τ) o' (g_tc (pr exp τ) o' (ho' ▸ k'))) =
            e (∑ j : n, newDirection g y τ h k j ^ p ^ exp *
              newDirection g y (pr exp τ) h' k' j) := by
          simp only [dotProduct, map_sum, map_mul, map_pow]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [h_dir_lt τ h hN k j o ho (fun h1 ↦ by simp [o, h1]) (fun h1 ↦ by simp [o, h1]),
            h_dir_lt (pr exp τ) h' hN' k' j o' ho'
              (fun h1' ↦ by simp [o', h1']) (fun h1' ↦ by simp [o', h1'])]
        rw [heq] at hdvd
        simpa using map_dvd e.symm hdvd
      · exact Finset.dvd_sum fun j _ ↦ (h_dir_ge (pr exp τ) h' hN' k' j).mul_left _
    · exact Finset.dvd_sum fun j _ ↦
        (dvd_pow (h_dir_ge τ h hN k j) (pow_pos (Fact.out : p.Prime).pos exp).ne').mul_right _
  · have h_sum_t (τ : Φ) :
        (if mark τ then 0 else a τ none) =
          ∑ h ∈ range N, if h = 1 ∧ τ ∉ marked then κ τ h else 0 := by
      by_cases h1N : 1 < N
      · rw [Finset.sum_eq_single 1]
        · by_cases hm : τ ∈ marked <;> simp [mark, a, h1N, hm]
        · intro b _ hb; simp [hb]
        · intro h1; exact (h1 (Finset.mem_range.mpr h1N)).elim
      · have hzero : ∀ b ∈ range N, b ≠ 1 := fun b hb h1 ↦ h1N (h1 ▸ Finset.mem_range.mp hb)
        rw [Finset.sum_eq_zero fun b hb ↦ by simp [hzero b hb]]
        simp [a, h1N]
    have h_sum_r (τ : Φ) :
        (∑ i : ι, a τ (some i)) = ∑ h ∈ range N, if h = 1 then 0 else κ τ h := by
      rw [← Fin.sum_univ_eq_sum_range (fun h ↦ if h = 1 then 0 else κ τ h)]
      simp only [Finset.sum_ite, Finset.sum_const_zero, zero_add]
      exact (Finset.sum_subtype (Finset.univ.filter fun h : Fin N ↦ h.val ≠ 1)
        (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
        (fun h : Fin N ↦ κ τ h.val)).symm
    have h_sum_B (τ : Φ) :
        (∑ i : ι, a τ (some i) * height i) =
          ∑ h ∈ range N, h * if h = 1 then 0 else κ τ h := by
      rw [← Fin.sum_univ_eq_sum_range (fun h ↦ h * if h = 1 then 0 else κ τ h)]
      have h_eq : (∑ h : Fin N, (h : ℕ) * if (h : ℕ) = 1 then 0 else κ τ h) =
          ∑ h ∈ Finset.univ.filter (fun h : Fin N ↦ h.val ≠ 1), κ τ h * h := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        by_cases h1 : (h : ℕ) = 1 <;> simp [h1, mul_comm]
      rw [h_eq]
      exact (Finset.sum_subtype (Finset.univ.filter fun h : Fin N ↦ h.val ≠ 1)
        (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
        (fun h : Fin N ↦ κ τ h.val * h.val)).symm
    have h_cost (exp : ℕ) (τ : Φ) :
        (TauCeti.directionDeductionCost height (a τ) (a (pr exp τ)) (p ^ exp)
            (mark τ) (mark (pr exp τ)) : ℝ) / (p ^ exp : ℕ) =
          deductionTerm p κ N marked τ (pr exp τ) exp := by
      have hq_pos : (0 : ℝ) < (p ^ exp : ℕ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos exp
      have hmin (x y : ℝ) : min x ((p ^ exp : ℝ) * y) / (p ^ exp : ℝ) = min (x / (p ^ exp : ℝ)) y := by
        have hq' : (0 : ℝ) < (p : ℝ) ^ exp := by exact_mod_cast hq_pos
        rw [div_eq_mul_inv, div_eq_mul_inv, min_mul_of_nonneg _ _ (inv_nonneg.mpr hq'.le)]
        congr 1
        field_simp
      simp only [TauCeti.directionDeductionCost_def, deductionTerm, h_sum_t, h_sum_r, h_sum_B,
        Nat.cast_add, Nat.cast_min, Nat.cast_mul, add_div, Nat.cast_pow, hmin]
    have h_rhs :
        (v ((∏ τ, ∏ o, (g_tc τ o).det ^ a τ o : v.valuationSubring) : ℂ_[p]) : ℝ) =
          ∏ τ : Φ, ∏ h : Fin N, ‖((g τ h).det : ℂ_[p])‖ ^ κ τ h := by
      change (v (v.valuationSubring.subtype (∏ τ, ∏ o, (g_tc τ o).det ^ a τ o)) : ℝ) = _
      simp only [map_prod, map_pow, NNReal.coe_prod, NNReal.coe_pow, ValuationSubring.subtype_apply]
      refine Finset.prod_congr rfl fun τ _ ↦ ?_
      rw [Fintype.prod_option]
      have h_some :
          ∏ i : ι, (v ((g_tc τ (some i)).det : ℂ_[p]) : ℝ) ^ a τ (some i) =
            ∏ h ∈ Finset.univ.filter (fun h : Fin N ↦ h.val ≠ 1), ‖((g τ h).det : ℂ_[p])‖ ^ κ τ h := by
        rw [Finset.prod_subtype (Finset.univ.filter fun h : Fin N ↦ h.val ≠ 1)
          (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
          (fun h : Fin N ↦ ‖((g τ h).det : ℂ_[p])‖ ^ κ τ h)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hdet : ((g τ i.1).det : ℂ_[p]) = ((g_tc τ (some i)).det : ℂ_[p]) := by
          simp only [g, i.1.isLt, ↓reduceDIte, i.2]
          rfl
        rw [hdet]; rfl
      rw [h_some]
      by_cases h1N : 1 < N
      · have h1_mem : (⟨1, h1N⟩ : Fin N) ∈ Finset.univ := Finset.mem_univ _
        have h_split :
            ∏ h : Fin N, ‖((g τ h).det : ℂ_[p])‖ ^ κ τ h =
              ‖((g τ (⟨1, h1N⟩ : Fin N)).det : ℂ_[p])‖ ^ κ τ 1 *
                ∏ h ∈ Finset.univ.filter (fun h : Fin N ↦ h.val ≠ 1),
                  ‖((g τ h).det : ℂ_[p])‖ ^ κ τ h := by
          rw [← Finset.mul_prod_erase Finset.univ _ h1_mem]
          congr 1
          refine Finset.prod_congr ?_ fun _ _ ↦ rfl
          ext h; simp [Fin.ext_iff]
        rw [h_split]
        congr 1
        have hdet : ((g τ (⟨1, h1N⟩ : Fin N)).det : ℂ_[p]) = ((g_tc τ none).det : ℂ_[p]) := by
          simp only [g, h1N, ↓reduceDIte]
          rfl
        simp only [a, h1N, ↓reduceIte, hdet]; rfl
      · have hall : (Finset.univ.filter fun h : Fin N ↦ h.val ≠ 1) = Finset.univ := by
          ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          omega
        simp [a, h1N, hall]
    calc ‖(π : ℂ_[p])‖ ^ ∑ exp ∈ S, ∑ τ : Φ, deductionTerm p κ N marked τ (pr exp τ) exp
        = (v (π : ℂ_[p]) : ℝ) ^ ∑ exp ∈ S, ∑ τ : Φ,
            (TauCeti.directionDeductionCost height (a τ) (a (pr exp τ)) (p ^ exp)
              (mark τ) (mark (pr exp τ)) : ℝ) / (p ^ exp : ℕ) := by
          simp only [h_cost]; rfl
      _ ≤ (v ((∏ τ, ∏ o, (g_tc τ o).det ^ a τ o : v.valuationSubring) : ℂ_[p]) : ℝ) := hg_budget
      _ = ∏ τ : Φ, ∏ h : Fin N, ‖((g τ h).det : ℂ_[p])‖ ^ κ τ h := h_rhs

end NullFrames
