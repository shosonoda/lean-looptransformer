import LoopTransformer.Sudoku.Defs

/-!
# The standard Sudoku grid

The grid of side `n * n` whose boxes are the `n × n` blocks: an instance of `Grid`, so that
the theorems about unit systems are not vacuous for Sudoku. Its unit system (rows, columns
and blocks) is `(Grid.standard n).units : UnitSystem (Cell (n * n)) UnitKind (Fin (n * n))
(n * n)`. For `n = 3` this is the usual `9 × 9` Sudoku.
-/

namespace LoopTransformer

/-- A cell of the grid of side `n * n` is given by its box and its position in the box:
`(r, c) ↦ ((r / n, c / n), (r % n, c % n))`, with the box coordinates paired into one index. -/
@[blueprint "def:standard-equiv"
  (statement := /-- For $N=n^2$, the bijection from the cells $(r,c)\in[N]\times[N]$
  to $[N]\times([n]\times[n])$ that sends a cell to its box and its position in the box:
  $(r,c)\mapsto\bigl((\lfloor r/n\rfloor,\lfloor c/n\rfloor),(r\bmod n,c\bmod n)\bigr)$,
  with the box coordinates paired into the index
  $\lfloor c/n\rfloor+n\lfloor r/n\rfloor\in[N]$. -/)]
def standardEquiv (n : ℕ) : Cell (n * n) ≃ Fin (n * n) × (Fin n × Fin n) :=
  ((finProdFinEquiv.symm.prodCongr finProdFinEquiv.symm).trans
    (Equiv.prodProdProdComm _ _ _ _)).trans (finProdFinEquiv.prodCongr (Equiv.refl _))

/-- The fibre of the first projection of an equivalence `α ≃ β × γ` over `b` has as many
elements as `γ`. -/
@[blueprint "lem:card-fiber-fst-equiv"
  (statement := /-- For a bijection $e\colon\alpha\to\beta\times\gamma$ and
  $b\in\beta$, the fibre $\{a\in\alpha:e(a)\in\{b\}\times\gamma\}$ has as many
  elements as $\gamma$. -/)]
theorem card_fiber_fst_equiv {α β γ : Type*} (e : α ≃ β × γ) (b : β) :
    Nat.card {a // (e a).1 = b} = Nat.card γ := by
  refine Nat.card_congr ?_
  refine
    { toFun := fun a => (e a.1).2
      invFun := fun c => ⟨e.symm (b, c), by simp⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro a
    apply Subtype.ext
    have h : e a.1 = (b, (e a.1).2) := Prod.ext a.2 rfl
    change e.symm (b, (e a.1).2) = a.1
    rw [← h, Equiv.symm_apply_apply]
  · intro c
    simp

/-- Every box of the standard grid has `n * n` cells. -/
@[blueprint "lem:standard-equiv-box-card"
  (statement := /-- For every box index $b\in[n^2]$, exactly $n^2$ cells of the grid of
  side $n^2$ have the box $b$, the box of a cell being the first component of its image
  under the standard bijection. -/)]
theorem standardEquiv_box_card (n : ℕ) (b : Fin (n * n)) :
    Nat.card {c : Cell (n * n) // (standardEquiv n c).1 = b} = n * n := by
  rw [card_fiber_fst_equiv (standardEquiv n) b, Nat.card_prod, Nat.card_fin]

/-- **The standard grid** of side `n * n`: the boxes are the `n × n` blocks. -/
@[blueprint "def:standard-grid"
  (statement := /-- The standard grid of side $N=n^2$: the box of the cell $(r,c)$ is the
  block $(\lfloor r/n\rfloor,\lfloor c/n\rfloor)$. Every box has $N$ cells. -/)]
def Grid.standard (n : ℕ) : Grid (n * n) where
  box c := (standardEquiv n c).1
  box_card := standardEquiv_box_card n

/-- The box index of a cell of the standard grid, as a number:
`⌊c / n⌋ + n ⌊r / n⌋` for the cell in row `r` and column `c`. -/
@[blueprint "lem:standard-grid-box"
  (statement := /-- In the standard grid the box of the cell $(r,c)$ has the index
  $\lfloor c/n\rfloor+n\lfloor r/n\rfloor$. -/)]
theorem Grid.standard_box_val (n : ℕ) (c : Cell (n * n)) :
    (((Grid.standard n).box c : Fin (n * n)) : ℕ) = c.2.val / n + n * (c.1.val / n) := by
  simp [Grid.standard, standardEquiv, finProdFinEquiv, Fin.divNat]

/-- Two cells of the standard grid are in the same box exactly when their rows lie in the
same band and their columns in the same stack. -/
@[blueprint "lem:standard-box-eq-iff"
  (statement := /-- In the standard grid the cells $(r,c)$ and $(r',c')$ are in the same
  box if and only if $\lfloor r/n\rfloor=\lfloor r'/n\rfloor$ and
  $\lfloor c/n\rfloor=\lfloor c'/n\rfloor$. -/)]
theorem Grid.standard_box_eq_iff (n : ℕ) (c c' : Cell (n * n)) :
    (Grid.standard n).box c = (Grid.standard n).box c' ↔
      c.1.val / n = c'.1.val / n ∧ c.2.val / n = c'.2.val / n := by
  by_cases hn : n = 0
  · subst hn
    exact Fin.elim0 c.1
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    rw [Fin.ext_iff, Grid.standard_box_val n c, Grid.standard_box_val n c']
    constructor
    · intro h
      have hq : c.2.val / n = c'.2.val / n := by
        have hmod := congrArg (fun x => x % n) h
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul c.2.isLt),
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul c'.2.isLt)] at hmod
        exact hmod
      have hp : c.1.val / n = c'.1.val / n := by
        rw [hq] at h
        exact Nat.mul_left_cancel hn_pos (Nat.add_left_cancel h)
      exact ⟨hp, hq⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2]

end LoopTransformer
