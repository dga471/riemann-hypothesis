module

public import Lib.DiscreteSeries.Theta.BlockRule
import TauCeti.RepresentationTheory.DiscreteSeries.CenterSystem

/-!
# Inserting a block into a parameter

The parameters of all chains and grids of spaces are built in one way. There are a stem and a finite
set C of centres, each with a length and a kind, down or up. For B ⊆ C the vector λ⁺_B consists of
the stem and the blocks c + [l_c], c ∈ B, and the sign of an entry is −1 to the power of the number
of centres outside B that are down and above it or up and below it. The parameter λ_B is λ⁺_B
lowered by ½ or by 0, as the parity of the rank requires. Everything is at one infinite place, and
entries are doubled.

Delegated to `TauCeti.RepresentationTheory.DiscreteSeries.CenterSystem`.

* `New.CentreSystem`, `New.CentreSystem.IsSeparated`, `New.CentreSystem.IsParam`: the data, the
  conditions on parities and distances, and the parameter λ_B on a space with these signs, up to a
  common sign σ.
* `New.CentreSystem.IsParam.isBlockRule_insert_of_down`,
  `New.CentreSystem.IsParam.isBlockRule_neg_insert_of_up`: the parameters before and after the
  insertion of a block correspond (`New.IsBlockRule`): the parameters themselves for a down centre,
  their negatives for an up centre.
-/

@[expose] public section

namespace New

open Fintype Finset
open TauCeti.DiscreteSeries (centeredBlock)

/-- A stem and a finite set of centres at one place. Each centre has a value, a length and a kind,
down or up. The entries of the stem are doubled; the values of the centres are not. -/
structure CentreSystem (ι : Type) where
  /-- The finite set C of centres. -/
  centres : Finset ι
  /-- The value of a centre. -/
  center : ι → ℤ
  /-- The length of the block that belongs to a centre. -/
  length : ι → ℕ
  /-- The kind of a centre: `true` for up, `false` for down. -/
  isUp : ι → Bool
  /-- The doubled entries of the stem. -/
  stem : Finset ℤ

namespace CentreSystem

section Definitions

variable {ι : Type} [DecidableEq ι] (X : CentreSystem ι)

/-- The doubled entries of the block c + [l_c], centred at the value of c and of length l_c. -/
def block (c : ι) : Finset ℤ := centeredBlock (X.center c) (X.length c)

/-- The doubled entries of λ⁺_B: the stem and the blocks of the centres in B. -/
def entries (B : Finset ι) : Finset ℤ := X.stem ∪ B.biUnion X.block

/-- The rank n_B: the length of the stem plus the lengths of the blocks in B. -/
def rank (B : Finset ι) : ℕ := #X.stem + ∑ c ∈ B, X.length c

/-- The doubled difference of λ⁺_B and λ_B: it is 1 if the length of the stem and #B are odd, and
0 otherwise. -/
def lowering (B : Finset ι) : ℤ := if Odd #X.stem ∧ Odd #B then 1 else 0

/-- The centre c counts for the doubled entry y: it is down and above y/2, or up and below y/2. -/
def CountsFor (c : ι) (y : ℤ) : Prop :=
  if X.isUp c then 2 * X.center c < y else y < 2 * X.center c

instance (c : ι) (y : ℤ) : Decidable (X.CountsFor c y) := by
  unfold CountsFor
  infer_instance

/-- The sign of the doubled entry y of λ⁺_B: it is −1 exactly if an odd number of the centres
outside B count for y. -/
def sign (B : Finset ι) (y : ℤ) : ℤˣ := (-1) ^ #{c ∈ X.centres \ B | X.CountsFor c y}

/-- All lengths have one parity, the stem lies in ½ + ℤ or in ℤ as they are even or odd, and each
centre c is at a distance of at least (h + l_c)/2 from the stem and from the other blocks. -/
structure IsSeparated (h : ℕ) : Prop where
  /-- The blocks have lengths of the same parity as the stem. -/
  length_mod_two : ∀ c ∈ X.centres, X.length c % 2 = #X.stem % 2
  /-- The doubled entries of the stem are odd if its length is even, and even if it is odd. -/
  odd_add_card : ∀ y ∈ X.stem, Odd (y + #X.stem)
  /-- The centres are far from the stem. -/
  stem_far : ∀ c ∈ X.centres, ∀ y ∈ X.stem, (h + X.length c : ℤ) ≤ |y - 2 * X.center c|
  /-- The centres are far from the blocks of the other centres. -/
  block_far : ∀ c ∈ X.centres, ∀ c' ∈ X.centres, c' ≠ c →
    ∀ y ∈ X.block c', (h + X.length c : ℤ) ≤ |y - 2 * X.center c|

/-- The vector l lists 2λ_B on a space of rank n_B, whose signs are those of the entries of λ⁺_B
times the common sign σ. -/
structure IsParam (B : Finset ι) (σ : ℤˣ) {n : Type} [Fintype n] {s : n → ℤˣ} (l : HCParam s) :
    Prop where
  /-- The space has rank n_B. -/
  card_eq : card n = X.rank B
  /-- Before the lowering the entries are those of λ⁺_B. -/
  image_eq : univ.image (fun x : n ↦ l x + X.lowering B) = X.entries B
  /-- The sign of a coordinate is σ times the sign of its entry. -/
  sign_eq : ∀ x : n, s x = σ * X.sign B (l x + X.lowering B)

end Definitions

/-- Dropping centres keeps the separation: if `X` is separated with gap h, then so is the system
with the same data and a subset C of the centres. -/
lemma IsSeparated.subset {ι : Type} {X : CentreSystem ι} {h : ℕ} (hX : X.IsSeparated h)
    {C : Finset ι} (hC : C ⊆ X.centres) : IsSeparated { X with centres := C } h where
  length_mod_two c hc := hX.length_mod_two c (hC hc)
  odd_add_card := hX.odd_add_card
  stem_far c hc := hX.stem_far c (hC hc)
  block_far c hc c' hc' := hX.block_far c (hC hc) c' (hC hc')

variable {ι : Type} [DecidableEq ι] {X : CentreSystem ι} {h : ℕ} {B : Finset ι} {c : ι} {y : ℤ}

/-- Inserting a centre `c` into `B` adjoins `X.block c` to the entries `X.entries B`. -/
lemma entries_insert : X.entries (insert c B) = X.entries B ∪ X.block c := by
  rw [entries, entries, biUnion_insert, union_comm (X.block c), union_assoc]

/-- Inserting a centre `c` outside `B` adds `X.length c` to the rank `X.rank B`. -/
lemma rank_insert (hcB : c ∉ B) : X.rank (insert c B) = X.rank B + X.length c := by
  rw [rank, rank, sum_insert hcB, add_comm (X.length c), add_assoc]

/-- Inserting the block of a centre c outside B changes the sign of the doubled entry y exactly if
c counts for y (it is down and above y/2, or up and below y/2). -/
lemma sign_eq_ite_sign_insert (hc : c ∈ X.centres) (hcB : c ∉ B) :
    X.sign B y = if X.CountsFor c y then -X.sign (insert c B) y else X.sign (insert c B) y := by
  have h_missing : X.centres \ B = insert c (X.centres \ insert c B) := by
    rw [sdiff_insert, insert_erase (mem_sdiff.2 ⟨hc, hcB⟩)]
  rw [sign, sign, h_missing, filter_insert]
  split_ifs
  · rw [card_insert_of_notMem (by simp), pow_succ, mul_neg_one]
  · rfl

section TauCetiBridge

private def toTauCeti (X : CentreSystem ι) :
    TauCeti.DiscreteSeries.CenterSystem {c // c ∈ X.centres} where
  center c := X.center c.1
  length c := X.length c.1
  kind c := if X.isUp c.1 then .up else .down
  stem := X.stem

private def liftSet (X : CentreSystem ι) (B : Finset ι) : Finset {c // c ∈ X.centres} :=
  Finset.univ.filter fun c ↦ c.1 ∈ B

private lemma mem_liftSet {c : {c // c ∈ X.centres}} : c ∈ X.liftSet B ↔ c.1 ∈ B := by
  simp [liftSet]

private lemma card_liftSet (hB : B ⊆ X.centres) : #(X.liftSet B) = #B :=
  Finset.card_bij (fun c _ ↦ c.1) (fun _ hc ↦ mem_liftSet.1 hc) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun c hc ↦ ⟨⟨c, hB hc⟩, mem_liftSet.2 hc, rfl⟩)

private lemma liftSet_insert (hc : c ∈ X.centres) :
    X.liftSet (insert c B) = insert ⟨c, hc⟩ (X.liftSet B) := by
  ext ⟨x, hx⟩
  simp [mem_liftSet]

private lemma toTauCeti_entries (hB : B ⊆ X.centres) :
    X.toTauCeti.entries (X.liftSet B) = X.entries B := by
  ext z
  simp only [TauCeti.DiscreteSeries.CenterSystem.mem_entries, entries, block, mem_union,
    mem_biUnion, mem_liftSet, toTauCeti]
  constructor
  · rintro (hz | ⟨⟨a, _⟩, ha, hz⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨a, ha, hz⟩
  · rintro (hz | ⟨a, ha, hz⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨⟨a, hB ha⟩, ha, hz⟩

private lemma toTauCeti_rank (hB : B ⊆ X.centres) :
    X.toTauCeti.rank (X.liftSet B) = X.rank B := by
  rw [TauCeti.DiscreteSeries.CenterSystem.rank_def, rank]
  dsimp only [toTauCeti]
  congr 1
  exact Finset.sum_bij (fun c _ ↦ c.1) (fun _ hc ↦ mem_liftSet.1 hc)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun c hc ↦ ⟨⟨c, hB hc⟩, mem_liftSet.2 hc, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma toTauCeti_lowering (hB : B ⊆ X.centres) :
    (X.toTauCeti.lowering (X.liftSet B) : ℤ) = X.lowering B := by
  rw [TauCeti.DiscreteSeries.CenterSystem.lowering_eq_mod_two, card_liftSet hB, lowering]
  dsimp only [toTauCeti]
  split_ifs with h
  · exact_mod_cast Nat.odd_iff.1 (Nat.odd_mul.2 h)
  · exact_mod_cast Nat.even_iff.1 (Nat.not_odd_iff_even.1 (h ∘ Nat.odd_mul.1))

omit [DecidableEq ι] in
private lemma toTauCeti_flips_iff (c : {c // c ∈ X.centres}) (y : ℤ) :
    X.toTauCeti.Flips c y ↔ X.CountsFor c.1 y := by
  rw [TauCeti.DiscreteSeries.CenterSystem.flips_iff]
  cases h : X.isUp c.1 <;> simp [CountsFor, toTauCeti, h]

private lemma toTauCeti_sign (y : ℤ) :
    X.toTauCeti.sign (X.liftSet B) y = X.sign B y := by
  rw [TauCeti.DiscreteSeries.CenterSystem.sign_def, sign]
  congr 1
  refine Finset.card_bij (fun c _ ↦ c.1) (fun c hc ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun c hc ↦ ?_)
  · simp only [mem_filter, mem_compl, mem_liftSet, toTauCeti_flips_iff] at hc
    exact mem_filter.2 ⟨mem_sdiff.2 ⟨c.2, hc.1⟩, hc.2⟩
  · simp only [mem_filter, mem_sdiff] at hc
    exact ⟨⟨c, hc.1.1⟩, mem_filter.2 ⟨mem_compl.2 (by simp [mem_liftSet, hc.1.2]),
      (toTauCeti_flips_iff ⟨c, hc.1.1⟩ y).2 hc.2⟩, rfl⟩

omit [DecidableEq ι] in
private lemma IsSeparated.toTauCeti (hX : X.IsSeparated h) : X.toTauCeti.IsSeparated h where
  even_length_add_card c := by
    have := hX.length_mod_two c.1 c.2
    rw [Nat.even_iff]
    dsimp only [CentreSystem.toTauCeti]
    omega
  odd_add_card := hX.odd_add_card
  le_abs_sub_of_mem_stem c y hy := hX.stem_far c.1 c.2 y hy
  le_abs_sub_of_mem_centeredBlock c c' hne y hy :=
    hX.block_far c.1 c.2 c'.1 c'.2 (fun h ↦ hne (Subtype.ext h).symm) y hy

private lemma IsParam.toTauCeti {n : Type} [Fintype n] {s : n → ℤˣ} {l : HCParam s} {σ : ℤˣ}
    (hl : X.IsParam B σ l) (hB : B ⊆ X.centres) :
    X.toTauCeti.IsParam (X.liftSet B) σ s l where
  card_eq := hl.card_eq.trans (toTauCeti_rank hB).symm
  image_eq := by simpa [toTauCeti_lowering hB, toTauCeti_entries hB] using hl.image_eq
  sign_eq x := by simpa [toTauCeti_lowering hB, toTauCeti_sign] using hl.sign_eq x

private lemma hasGap_of_tauCeti {n : Type} [Fintype n] {s : n → ℤˣ} {l : HCParam s} {g : ℕ}
    (h : TauCeti.DiscreteSeries.HasGap g s l) : l.HasGap g :=
  ⟨h.injective, h.parity, h.gap_le⟩

private lemma isBlockRule_of_tauCeti {n n' : Type} [Fintype n] [Fintype n']
    {s : n → ℤˣ} {t : n' → ℤˣ} {γ γ' : ℤ} {l : HCParam s} {l' : HCParam t}
    (h : TauCeti.DiscreteSeries.IsBlockRule (500 * (card n + card n') ^ 3) s t γ γ' l l') :
    IsBlockRule γ γ' l l' :=
  ⟨hasGap_of_tauCeti h.left, hasGap_of_tauCeti h.right, h.entries_of_le, h.entries_of_ge,
    h.sign_of_pos, h.sign_of_neg⟩

end TauCetiBridge

variable {n n' : Type} [Fintype n] [Fintype n'] {s : n → ℤˣ} {t : n' → ℤˣ}
  {l : HCParam s} {l' : HCParam t} {σ : ℤˣ}

/-- If l lists 2λ_B on the space with signs s and common sign σ, then it lists 2λ_B on the opposite
space, with signs −s and common sign −σ (`toHCParam (-s) l` is l, read for the signs −s). -/
lemma IsParam.neg_signs (hl : X.IsParam B σ l) : X.IsParam B (-σ) (toHCParam (-s) l) where
  card_eq := hl.card_eq
  image_eq := hl.image_eq
  sign_eq x := by rw [Pi.neg_apply, hl.sign_eq, neg_mul]

/-- Let X be a system with separation h and B a set of its centres. Let l list 2λ_B on a space of
rank n: λ_B consists of the stem and the blocks of the centres in B, lowered by ½ or 0, and the
sign of a coordinate is σ times −1 to the number of centres outside B that count for its entry.
Then l has gap h: its entries are distinct and congruent to n − 1 mod 2, and the entries of λ_B at
coordinates of opposite signs are at least h apart. -/
theorem IsParam.hasGap (hl : X.IsParam B σ l) (hX : X.IsSeparated h) (hB : B ⊆ X.centres) :
    l.HasGap h :=
  hasGap_of_tauCeti ((hl.toTauCeti hB).hasGap hX.toTauCeti)

/-- Let X be separated with bound h (`IsSeparated h`), B ⊆ `X.centres`, c a centre outside B with
`X.isUp c = false`, B' = B ∪ {c}. Let l list 2λ_B and l' list 2λ_B' for one sign σ on spaces of
ranks `card n`, `card n'`. Here λ_B is the stem of X together with the blocks of the centres in B,
lowered by ½ or 0. If h ≥ 500(`card n` + `card n'`)³, then l and l' satisfy the block rule with
γ = `X.center c` + ⌊`card n`/2⌋ and γ' = `X.center c` + ⌊`card n'`/2⌋. -/
theorem IsParam.isBlockRule_insert_of_down {B' : Finset ι} (hl : X.IsParam B σ l)
    (hl' : X.IsParam B' σ l') (h_insert : B' = insert c B) (hX : X.IsSeparated h)
    (hB : B ⊆ X.centres) (hc : c ∈ X.centres) (hcB : c ∉ B)
    (h_gap : 500 * (card n + card n') ^ 3 ≤ h) (h_down : X.isUp c = false) :
    IsBlockRule (X.center c + (card n : ℤ) / 2) (X.center c + (card n' : ℤ) / 2) l l' := by
  subst h_insert
  have h_tc := (hl.toTauCeti hB).isBlockRule_insert hX.toTauCeti (c := ⟨c, hc⟩)
    (by simpa [mem_liftSet] using hcB) (by dsimp only [CentreSystem.toTauCeti]; simp [h_down]) h_gap
    (liftSet_insert hc ▸ hl'.toTauCeti (insert_subset hc hB))
  simpa only [CentreSystem.toTauCeti, Int.natCast_ediv, Nat.cast_ofNat] using
    isBlockRule_of_tauCeti h_tc

/-- Let X have separation h, let B be a set of its centres, c a centre outside B that is up, B' = B
∪ {c}. Let l list 2λ_B and l' list 2λ_B' for one sign σ on spaces of ranks n, n', where λ_B is the
stem with the blocks of B, lowered by ½ or 0. If h ≥ 500(n + n')³, then −l and −l' satisfy the block
rule with γ = −c + ⌈n/2⌉, γ' = −c + ⌈n'/2⌉: both have the gap 500(n + n')³, the shifted entries of
−l' are those of −l and a block centred at 0, and the coordinates of a common shifted entry have
equal signs if it is positive and opposite signs if it is negative. -/
theorem IsParam.isBlockRule_neg_insert_of_up {B' : Finset ι} (hl : X.IsParam B σ l)
    (hl' : X.IsParam B' σ l') (h_insert : B' = insert c B) (hX : X.IsSeparated h)
    (hB : B ⊆ X.centres) (hc : c ∈ X.centres) (hcB : c ∉ B)
    (h_gap : 500 * (card n + card n') ^ 3 ≤ h) (h_up : X.isUp c = true) :
    IsBlockRule (-X.center c + ((card n : ℤ) + 1) / 2) (-X.center c + ((card n' : ℤ) + 1) / 2)
      (-l) (-l') := by
  subst h_insert
  have h_tc := (hl.toTauCeti hB).isBlockRule_neg_insert hX.toTauCeti (c := ⟨c, hc⟩)
    (by simpa [mem_liftSet] using hcB) (by dsimp only [CentreSystem.toTauCeti]; simp [h_up]) h_gap
    (liftSet_insert hc ▸ hl'.toTauCeti (insert_subset hc hB))
  simpa only [CentreSystem.toTauCeti, Int.natCast_ediv, Nat.cast_add, Nat.cast_one,
    Nat.cast_ofNat] using isBlockRule_of_tauCeti h_tc

end CentreSystem

end New
