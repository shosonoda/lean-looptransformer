import LoopTransformer.Sudoku.Defs

/-!
# The weight-tied block for singles propagation

Definition module for the construction of Theorem `thm:block` (Appendix A.2 of the paper).

The block is defined for a unit system `S : UnitSystem C κ B N` with finitely many cells,
kinds and unit indices; for Sudoku (`Grid.units`) there are three kinds of units, hence
three heads. Token `i` (a cell) carries a candidate vector `c i : Fin N → ℝ`; the block is
written with softmax attention and ReLU only, exactly as in the paper:

* `relu`, `clip z = relu (2z - 1/2) - relu (2z - 3/2)`;
* head `u : κ` (for Sudoku: row, column, box) uses as query and key the `u`-component of
  the one-hot positional code, scaled by `√β`, so that the logit is `β` for tokens of the
  same unit and `0` otherwise (`UnitSystem.logit`, `UnitSystem.attnWeight`,
  `UnitSystem.attn`);
* preprocessing `d_i = relu (c_i - (𝟙ᵀ c_i - 1) 𝟙)` (`pre`);
* attention 1 and its MLP (`UnitSystem.elimLayer`), attention 2 and its MLP
  (`UnitSystem.hidLayer`);
* `UnitSystem.block β` is one loop. The weights do not depend on the position or on the
  loop.

`encode E` is the binary candidate array of a state `E`.
-/

namespace LoopTransformer

noncomputable section

/-- `ReLU(z) = max(z, 0)`. -/
@[blueprint "def:relu"
  (statement := /-- $\operatorname{ReLU}(z)=\max(z,0)$. -/)]
def relu (z : ℝ) : ℝ := max z 0

/-- `clip(z) = ReLU(2z - 1/2) - ReLU(2z - 3/2)`, which maps `z ≤ 1/4` to `0` and
`z ≥ 3/4` to `1`. -/
@[blueprint "def:clip"
  (statement := /-- $\operatorname{clip}(z)=\operatorname{ReLU}(2z-\tfrac12)-
  \operatorname{ReLU}(2z-\tfrac32)$, which maps $z\le\tfrac14$ to $0$ and $z\ge\tfrac34$
  to $1$. -/)]
def clip (z : ℝ) : ℝ := relu (2 * z - 1 / 2) - relu (2 * z - 3 / 2)

/-- The array of candidate vectors of the tokens: `c i k` is the entry of token (cell) `i`
at digit `k`. -/
@[blueprint "def:tokens"
  (statement := /-- The token array: one token per cell, and the token of cell $i$ carries
  a candidate vector $c_i\in\mathbb R^N$ indexed by the digits. -/)]
abbrev Tokens (C : Type*) (N : ℕ) : Type _ := C → Fin N → ℝ

/-- The preprocessing `d_i = ReLU(c_i - (𝟙ᵀ c_i - 1) 𝟙)`: for a binary `c_i` with one
candidate `d_i = c_i`, and with two or more candidates `d_i = 0`. -/
@[blueprint "def:block-pre"
  (statement := /-- Preprocessing:
  $d_i=\operatorname{ReLU}\bigl(c_i-(\mathbf 1^\top c_i-1)\mathbf 1\bigr)$. -/)]
def pre {C : Type*} {N : ℕ} (c : Tokens C N) : Tokens C N :=
  fun i k => relu (c i k - (∑ k', c i k' - 1))

/-- The binary candidate array of a state: entry `1` if the digit is a candidate of the
cell and `0` if it is excluded. -/
@[blueprint "def:encode"
  (statement := /-- A state $E$ is encoded by the binary candidate vectors
  $c_i\in\{0,1\}^N$, $c_i[k]=1$ if and only if $(i,k)\notin E$. -/)]
def encode {C : Type*} {N : ℕ} (E : Set (C × Fin N)) : Tokens C N :=
  open Classical in fun i k => if (i, k) ∈ E then 0 else 1

namespace UnitSystem

variable {C κ B : Type*} {N : ℕ} (S : UnitSystem C κ B N)

/-- The one-hot positional code of the index of the unit of kind `u` of a cell. -/
@[blueprint "def:pos-code"
  (statement := /-- The positional code of a token consists of the one-hot codes of the
  indices of its units, one code for every kind (for Sudoku: of its row, column and box
  indices). -/)]
def posCode [DecidableEq B] (u : κ) (i : C) : B → ℝ :=
  fun b => if S.unit u i = b then 1 else 0

/-- The attention logit of head `u`: the inner product of the query of `i` and the key of
`j`, both equal to the `u`-component of the positional code scaled by `√β`. -/
@[blueprint "def:logit"
  (statement := /-- There is one head for every kind $u\in\kappa$ of unit (for Sudoku:
  $u\in\{\text{row},\text{column},\text{box}\}$). Head $u$ uses as query and
  key the $u$-component of the positional code, scaled by $\sqrt\beta$; the logit of the
  pair $(i,j)$ is the inner product of the query of $i$ and the key of $j$. -/)]
def logit [Fintype B] [DecidableEq B] (β : ℝ) (u : κ) (i j : C) : ℝ :=
  ∑ b, (Real.sqrt β * S.posCode u i b) * (Real.sqrt β * S.posCode u j b)

/-- The softmax attention weight that token `i` puts on token `j` in head `u`. -/
@[blueprint "def:attn-weight"
  (statement := /-- The attention weights are the softmax of the logits over all
  tokens. -/)]
def attnWeight [Fintype C] [Fintype B] [DecidableEq B] (β : ℝ) (u : κ) (i j : C) : ℝ :=
  Real.exp (S.logit β u i j) / ∑ j', Real.exp (S.logit β u i j')

/-- The output of the softmax attention head `u` on the values `v`. -/
@[blueprint "def:attn"
  (statement := /-- The output of head $u$ at token $i$ is the attention-weighted average
  of the value vectors. -/)]
def attn [Fintype C] [Fintype B] [DecidableEq B] (β : ℝ) (u : κ) (v : Tokens C N) :
    Tokens C N :=
  fun i k => ∑ j, S.attnWeight β u i j * v j k

variable [Fintype C] [Fintype κ] [Fintype B] [DecidableEq B]

/-- Attention 1 with its MLPs (elimination): with `d = pre c`, `m^u` the head outputs on
`d` and `S_i = N ∑ᵤ m_i^u - |κ| d_i`, the update is `c_i ← clip (ReLU (c_i - clip S_i))`.
For Sudoku, `S_i = N (m_i^row + m_i^col + m_i^box) - 3 d_i`. -/
@[blueprint "def:elim-layer"
  (statement := /-- Attention 1: with $m_i^u$ the output of head $u$ on $d$ and
  $S_i=N\sum_{u\in\kappa}m_i^u-|\kappa|\,d_i$ (for Sudoku,
  $S_i=N(m_i^{\mathrm{row}}+m_i^{\mathrm{col}}+m_i^{\mathrm{box}})-3d_i$), update
  $c_i\leftarrow\operatorname{clip}\bigl(\operatorname{ReLU}(c_i-\operatorname{clip}(S_i))
  \bigr)$. -/)]
def elimLayer (β : ℝ) (c : Tokens C N) : Tokens C N :=
  fun i k =>
    clip (relu (c i k - clip ((N : ℝ) * ∑ u, S.attn β u (pre c) i k
      - (Fintype.card κ : ℝ) * pre c i k)))

/-- The mark `g_i` of attention 2: with `n_i^u = N ·` (output of head `u` on `c`) and
`e_i^u = ReLU(2 - n_i^u) - ReLU(1 - n_i^u)`,
`g_i = clip (ReLU (c_i + clip (∑ᵤ clip e_i^u) - 1))`. -/
@[blueprint "def:hid-mark"
  (statement := /-- Attention 2: the same heads applied to $c$ give $n_i^u$ ($N$
  times the head output); let
  $e_i^u=\operatorname{ReLU}(2-n_i^u)-\operatorname{ReLU}(1-n_i^u)$ and
  $g_i=\operatorname{clip}\bigl(\operatorname{ReLU}(c_i+\operatorname{clip}(\sum_u
  \operatorname{clip}(e_i^u))-1)\bigr)$. -/)]
def hidMark (β : ℝ) (c : Tokens C N) : Tokens C N :=
  fun i k =>
    clip (relu (c i k
      + clip (∑ u, clip (relu (2 - (N : ℝ) * S.attn β u c i k)
          - relu (1 - (N : ℝ) * S.attn β u c i k)))
      - 1))

/-- Attention 2 with its MLPs (hidden single):
`c_i ← clip (ReLU (c_i - (𝟙ᵀ g_i) 𝟙 + g_i))`. -/
@[blueprint "def:hid-layer"
  (statement := /-- Update
  $c_i\leftarrow\operatorname{clip}\bigl(\operatorname{ReLU}(c_i-(\mathbf 1^\top g_i)\mathbf 1
  +g_i)\bigr)$. -/)]
def hidLayer (β : ℝ) (c : Tokens C N) : Tokens C N :=
  fun i k => clip (relu (c i k - ∑ k', S.hidMark β c i k' + S.hidMark β c i k))

/-- One loop of the block `F`: attention 1 with its MLPs, then attention 2 with its MLPs. -/
@[blueprint "def:block"
  (statement := /-- The block $F$ is attention 1 with its MLPs followed by attention 2
  with its MLPs; its weights are shared across positions and loops. -/)]
def block (β : ℝ) (c : Tokens C N) : Tokens C N := S.hidLayer β (S.elimLayer β c)

end UnitSystem

end

end LoopTransformer
