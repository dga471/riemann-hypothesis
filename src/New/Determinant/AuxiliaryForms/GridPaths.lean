module

public import Lib.Speed
import TauCeti.Combinatorics.GridPath.TwoGrid

/-!
# Monotone paths through two square grids, and their turns

Adapter preserving `New.GridPath` and `New.TwoGridPath` (with their constructors and dot-notation
namespaces) while delegating all theorems to `TauCeti.Combinatorics.GridPath.{Basic, TwoGrid}`.
-/

@[expose] public section

noncomputable section

namespace New

open Finset

/-- A monotone path in a grid from the node `(a₀, b₀)` to the node `(a, b)`: each step lowers the
second index or raises the first. -/
inductive GridPath (a₀ b₀ : ℕ) : ℕ → ℕ → Type
  /-- The path without steps. -/
  | nil : GridPath a₀ b₀ a₀ b₀
  /-- A path followed by the step from `(a, b + 1)` to `(a, b)`. -/
  | down {a b : ℕ} (p : GridPath a₀ b₀ a (b + 1)) : GridPath a₀ b₀ a b
  /-- A path followed by the step from `(a, b)` to `(a + 1, b)`. -/
  | right {a b : ℕ} (p : GridPath a₀ b₀ a b) : GridPath a₀ b₀ (a + 1) b

namespace GridPath

variable {a₀ b₀ a b a' b' m : ℕ}

/-- One path followed by another. -/
def append (p : GridPath a₀ b₀ a b) : ∀ {a' b' : ℕ}, GridPath a b a' b' → GridPath a₀ b₀ a' b'
  | _, _, nil => p
  | _, _, down q => (p.append q).down
  | _, _, right q => (p.append q).right

/-- The path down the first column, from `(0, m)` to `(0, b)`. -/
def column (hb : b ≤ m) : GridPath 0 m 0 b :=
  Nat.decreasingInduction (motive := fun b _ ↦ GridPath 0 m 0 b) (fun _ _ p ↦ p.down) nil hb

/-- The path along the row `m`, from `(0, m)` to `(a, m)`. -/
def row (m : ℕ) : ∀ a : ℕ, GridPath 0 m a m
  | 0 => nil
  | a + 1 => (row m a).right

private def toTauCeti : ∀ {a b : ℕ}, GridPath a₀ b₀ a b → TauCeti.GridPath a₀ b₀ a b
  | _, _, nil => .nil
  | _, _, down p => p.toTauCeti.down
  | _, _, right p => p.toTauCeti.right

private def ofTauCeti : ∀ {a b : ℕ}, TauCeti.GridPath a₀ b₀ a b → GridPath a₀ b₀ a b
  | _, _, .nil => nil
  | _, _, .down p => (ofTauCeti p).down
  | _, _, .right p => (ofTauCeti p).right

private lemma toTauCeti_ofTauCeti (p : TauCeti.GridPath a₀ b₀ a b) :
    (ofTauCeti p).toTauCeti = p := by
  induction p <;> simp [toTauCeti, ofTauCeti, *]

private lemma ofTauCeti_toTauCeti (p : GridPath a₀ b₀ a b) :
    ofTauCeti p.toTauCeti = p := by
  induction p <;> simp [toTauCeti, ofTauCeti, *]

private lemma toTauCeti_injective :
    Function.Injective (toTauCeti (a₀ := a₀) (b₀ := b₀) (a := a) (b := b)) :=
  Function.LeftInverse.injective ofTauCeti_toTauCeti

private lemma toTauCeti_append (p : GridPath a₀ b₀ a b) (q : GridPath a b a' b') :
    (p.append q).toTauCeti = p.toTauCeti.append q.toTauCeti := by
  induction q <;> simp [append, toTauCeti, *]

private lemma ofTauCeti_append (p : TauCeti.GridPath a₀ b₀ a b) (q : TauCeti.GridPath a b a' b') :
    ofTauCeti (p.append q) = (ofTauCeti p).append (ofTauCeti q) := by
  induction q <;> simp [append, ofTauCeti, *]

private lemma toTauCeti_column (hb : b ≤ m) :
    (column hb).toTauCeti = TauCeti.GridPath.column hb := by
  induction hb using Nat.decreasingInduction with
  | self =>
    rw [column, Nat.decreasingInduction_self, TauCeti.GridPath.column_self]; rfl
  | of_succ b hb ih =>
    rw [column, Nat.decreasingInduction_succ_left (smn := hb),
      TauCeti.GridPath.column_of_lt hb]
    exact congrArg TauCeti.GridPath.down ih

private lemma toTauCeti_row (m a : ℕ) : (row m a).toTauCeti = TauCeti.GridPath.row m a := by
  induction a <;> simp [row, toTauCeti, *]

/-- The column path from `(0, m)` to `(0, m)` along the first column is the empty path `nil`. -/
lemma column_self : column (le_refl m) = nil :=
  toTauCeti_injective <| by rw [toTauCeti_column, TauCeti.GridPath.column_self]; rfl

/-- The path down the first column from `(0, m)` to `(0, b)`, for `b < m`, is the one to
`(0, b + 1)` followed by a step down. -/
lemma column_of_lt (hb : b < m) : column hb.le = (column hb).down :=
  toTauCeti_injective <| by rw [toTauCeti_column, toTauCeti, toTauCeti_column,
    TauCeti.GridPath.column_of_lt hb]

/-- Along a path from `(a₀, b₀)` to `(a, b)` the first index does not fall and the second does
not grow. -/
lemma le_and_le (p : GridPath a₀ b₀ a b) : a₀ ≤ a ∧ b ≤ b₀ :=
  p.toTauCeti.le_and_le

end GridPath

/-- A path from `(m, 0)` to `(0, m)` by steps up or left, through the two grids. -/
structure TwoGridPath (m : ℕ) where
  /-- The index `l` of the node `(l, l)` at which the path meets the diagonal. -/
  diagonalIndex : ℕ
  /-- The halves in the two grids, each recorded as a path from `(0, m)` to the diagonal node. -/
  half : Bool → GridPath 0 m diagonalIndex diagonalIndex

namespace TwoGridPath

variable {m : ℕ} {Γ Γ' : TwoGridPath m} {s : ℕ × ℕ}

/-- The first path, through `(0, 0)`. -/
def first (m : ℕ) : TwoGridPath m := ⟨0, fun _ : Bool ↦ .column m.zero_le⟩

/-- The last path, through `(m, m)`. -/
def last (m : ℕ) : TwoGridPath m := ⟨m, fun _ : Bool ↦ .row m m⟩

/-- `Turn Γ (i, j) Γ'`: the path `Γ` reaches `(i, j)` from the right and leaves it upwards, and `Γ'`
arises from `Γ` by replacing the node `(i, j)` by `(i + 1, j + 1)`. -/
inductive Turn : TwoGridPath m → ℕ × ℕ → TwoGridPath m → Prop
  /-- A turn off the diagonal, at a corner `(a, b)` where one half comes down and leaves to the
  right. For `half true` the node has the indices `(b, a)`. -/
  | inner (Γ : TwoGridPath m) (z : Bool) {a b : ℕ} (q : GridPath 0 m a (b + 1))
      (r : GridPath (a + 1) b Γ.diagonalIndex Γ.diagonalIndex)
      (hΓ : Γ.half z = q.down.right.append r) :
      Turn Γ (bif z then (b, a) else (a, b))
        ⟨Γ.diagonalIndex, Function.update Γ.half z (q.right.down.append r)⟩
  /-- A turn on the diagonal: both halves end with a step down. -/
  | diagonal {j : ℕ} (q : Bool → GridPath 0 m j (j + 1)) :
      Turn ⟨j, fun z : Bool ↦ (q z).down⟩ (j, j) ⟨j + 1, fun z : Bool ↦ (q z).right⟩

private def toTauCeti (Γ : TwoGridPath m) : TauCeti.TwoGridPath m :=
  ⟨Γ.diagonalIndex, fun z ↦ (Γ.half z).toTauCeti⟩

private def ofTauCeti (Γ : TauCeti.TwoGridPath m) : TwoGridPath m :=
  ⟨Γ.diagonalIndex, fun z ↦ GridPath.ofTauCeti (Γ.half z)⟩

private lemma ofTauCeti_toTauCeti (Γ : TwoGridPath m) : ofTauCeti Γ.toTauCeti = Γ := by
  cases Γ; simp [toTauCeti, ofTauCeti, GridPath.ofTauCeti_toTauCeti]

private lemma toTauCeti_first : (first m).toTauCeti = TauCeti.TwoGridPath.first m := by
  simp [first, toTauCeti, TauCeti.TwoGridPath.first, GridPath.toTauCeti_column]

private lemma toTauCeti_last : (last m).toTauCeti = TauCeti.TwoGridPath.last m := by
  simp [last, toTauCeti, TauCeti.TwoGridPath.last, GridPath.toTauCeti_row]

private lemma ofTauCeti_first : ofTauCeti (TauCeti.TwoGridPath.first m) = first m := by
  rw [← toTauCeti_first, ofTauCeti_toTauCeti]

private lemma ofTauCeti_last : ofTauCeti (TauCeti.TwoGridPath.last m) = last m := by
  rw [← toTauCeti_last, ofTauCeti_toTauCeti]

private lemma Turn.toTauCeti (h_turn : Γ.Turn s Γ') : Γ.toTauCeti.Turn s Γ'.toTauCeti := by
  cases h_turn with
  | @inner Γ z a b q r hΓ =>
    have h_upd : (fun w ↦ (Function.update Γ.half z (q.right.down.append r) w).toTauCeti) =
        Function.update Γ.toTauCeti.half z (q.toTauCeti.right.down.append r.toTauCeti) := by
      funext w
      by_cases hw : w = z <;>
        simp [hw, TwoGridPath.toTauCeti, GridPath.toTauCeti_append, GridPath.toTauCeti]
    have h1 := TauCeti.TwoGridPath.Turn.inner Γ.toTauCeti z q.toTauCeti r.toTauCeti (by
      simp [TwoGridPath.toTauCeti, hΓ, GridPath.toTauCeti_append, GridPath.toTauCeti])
    simpa [TwoGridPath.toTauCeti, h_upd] using h1
  | diagonal q =>
    exact TauCeti.TwoGridPath.Turn.diagonal (fun z ↦ (q z).toTauCeti)

private lemma Turn.ofTauCeti {Γ Γ' : TauCeti.TwoGridPath m} (h_turn : Γ.Turn s Γ') :
    (ofTauCeti Γ).Turn s (ofTauCeti Γ') := by
  cases h_turn with
  | @inner Γ z a b q r hΓ =>
    have h_upd : (fun w ↦ GridPath.ofTauCeti
          (Function.update Γ.half z (q.right.down.append r) w)) =
        Function.update (ofTauCeti Γ).half z
          ((GridPath.ofTauCeti q).right.down.append (GridPath.ofTauCeti r)) := by
      funext w
      by_cases hw : w = z <;>
        simp [hw, TwoGridPath.ofTauCeti, GridPath.ofTauCeti_append, GridPath.ofTauCeti]
    have h1 := Turn.inner (ofTauCeti Γ) z (GridPath.ofTauCeti q) (GridPath.ofTauCeti r) (by
      simp [TwoGridPath.ofTauCeti, hΓ, GridPath.ofTauCeti_append, GridPath.ofTauCeti])
    simpa [TwoGridPath.ofTauCeti, h_upd] using h1
  | diagonal q =>
    exact Turn.diagonal (fun z ↦ GridPath.ofTauCeti (q z))

/-- A path from `(m, 0)` to `(0, m)` meets the diagonal at a node with indices at most `m`. -/
lemma diagonalIndex_le (Γ : TwoGridPath m) : Γ.diagonalIndex ≤ m :=
  Γ.toTauCeti.diagonalIndex_le

/-- If a path from `(m, 0)` to `(0, m)` has a turn at the node `s = (i, j)`, then `i, j < m`. -/
lemma Turn.mem_product (h_turn : Γ.Turn s Γ') : s ∈ range m ×ˢ range m :=
  h_turn.toTauCeti.mem_product

/-- For `i < j`, a turn at `(i,j)` replaces a down-right corner in `Γ.half false`.
In the reflected half the same corner is recorded at `(j,i)`. -/
lemma Turn.exists_corner {i j : ℕ} {z : Bool}
    (h_turn : Γ.Turn (bif z then (j, i) else (i, j)) Γ') (hij : i < j) :
    ∃ (q : GridPath 0 m i (j + 1)) (r : GridPath (i + 1) j Γ.diagonalIndex Γ.diagonalIndex),
      Γ.half z = q.down.right.append r ∧
      Γ' = ⟨Γ.diagonalIndex, Function.update Γ.half z (q.right.down.append r)⟩ := by
  have h_tc : ∃ (q : TauCeti.GridPath 0 m i (j + 1))
      (r : TauCeti.GridPath (i + 1) j Γ.diagonalIndex Γ.diagonalIndex),
      Γ.toTauCeti.half z = q.down.right.append r ∧
      Γ'.toTauCeti = ⟨Γ.diagonalIndex, Function.update Γ.toTauCeti.half z (q.right.down.append r)⟩ := by
    cases z
    · exact h_turn.toTauCeti.exists_half_false_eq_of_lt hij
    · exact h_turn.toTauCeti.exists_half_true_eq_of_gt hij
  obtain ⟨q, r, h1, h2⟩ := h_tc
  refine ⟨GridPath.ofTauCeti q, GridPath.ofTauCeti r, ?_, ?_⟩
  · have := congrArg GridPath.ofTauCeti h1
    simpa [TwoGridPath.toTauCeti, GridPath.ofTauCeti_toTauCeti,
      GridPath.ofTauCeti_append, GridPath.ofTauCeti] using this
  · rw [← ofTauCeti_toTauCeti Γ', h2]
    dsimp only [TwoGridPath.ofTauCeti]
    congr 1
    funext w
    by_cases hw : w = z <;>
      simp [hw, TwoGridPath.toTauCeti, GridPath.ofTauCeti_toTauCeti,
        GridPath.ofTauCeti_append, GridPath.ofTauCeti]

/-- A turn at `(j, j)` takes place on the diagonal: both halves reach `(j, j + 1)`, and their last
step, down to `(j, j)`, is replaced by the step right to `(j + 1, j + 1)`. -/
lemma Turn.exists_eq_down_and_eq_right {j : ℕ} (h_turn : Γ.Turn (j, j) Γ') :
    ∃ q : Bool → GridPath 0 m j (j + 1),
      Γ = ⟨j, fun z : Bool ↦ (q z).down⟩ ∧
      Γ' = ⟨j + 1, fun z : Bool ↦ (q z).right⟩ := by
  obtain ⟨q, h1, h2⟩ := h_turn.toTauCeti.exists_eq_down_and_eq_right
  exact ⟨fun z ↦ GridPath.ofTauCeti (q z),
    by rw [← ofTauCeti_toTauCeti Γ, h1]; rfl,
    by rw [← ofTauCeti_toTauCeti Γ', h2]; rfl⟩

/-- Induction backwards along turns, from the last path to the first. -/
lemma turn_induction {motive : TwoGridPath m → Finset (ℕ × ℕ) → Prop} (h_last : motive (last m) ∅)
    (h_turn : ∀ (Γ : TwoGridPath m) (s : ℕ × ℕ) (Γ' : TwoGridPath m) (T : Finset (ℕ × ℕ)),
      Γ.Turn s Γ' → s ∉ T → motive Γ' T → motive Γ (insert s T)) :
    motive (first m) (range m ×ˢ range m) := by
  rw [← ofTauCeti_first]
  exact TauCeti.TwoGridPath.turn_induction (motive := fun Γ T ↦ motive (TwoGridPath.ofTauCeti Γ) T)
    (by rwa [ofTauCeti_last])
    (fun Γ s Γ' T ht hs hm ↦ h_turn _ s _ T (Turn.ofTauCeti ht) hs hm)

end TwoGridPath

end New

end
