import LoopTransformer.Block.Defs
import LoopTransformer.Sudoku.Rules

/-!
# The weight-tied block executes singles propagation (Theorem `thm:block`)

The block of `LoopTransformer.Block.Defs`, built from softmax attention and ReLU, computes
`Φ = 𝖧 ∘ 𝖤` exactly on the binary states in which every cell has a candidate, as soon as
the attention scale satisfies `β ≥ log (4 |κ| |C|)`. Here the block belongs to a unit
system `S : UnitSystem C κ B N` with `|C|` cells (tokens) and `|κ|` kinds of units (heads).
For Sudoku, `|κ| = 3` and `|C| = N²`, so the condition is `β ≥ log (12 N²)`; the paper
states it as `β ≥ log (24 N²)`.

The file is organized as follows.

* The ReLU gadgets: `clip` maps `z ≤ 1/4` to `0` and `z ≥ 3/4` to `1` (`clip_of_le`,
  `clip_of_ge`), and the gadgets of attention 2 on reals.
* The binary encoding: its entries (`encode_of_mem`, `encode_of_not_mem`) and the
  preprocessing on it (`pre_encode_of_single`, `pre_encode_of_not_single`).
* One softmax head: every unit has `N` cells (`UnitSystem.card_unit`), the logit is `β` on
  the unit and `0` outside (`UnitSystem.logit_eq`), the precision bounds
  (`UnitSystem.attn_precision_sharp`, `UnitSystem.attn_precision`) and the consequence
  `1 / (4 |κ|)` for `β ≥ log (4 |κ| |C|)` (`UnitSystem.attn_close`).
* The two layers (`UnitSystem.elimLayer_encode`, `UnitSystem.hidLayer_encode`), one loop
  (`UnitSystem.block_encode`) and its iterates: as long as no cell has lost all its
  candidates (`UnitSystem.block_iterate_of_nonempty`), in particular on every solvable
  puzzle (`UnitSystem.block_iterate`).
* Sudoku (`Grid.block_iterate`, `Grid.block_iterate_sharp`) and Latin squares
  (`UnitSystem.latinSquare_block_iterate`).
-/

namespace LoopTransformer

/-! ## The ReLU gadgets -/

/-- `ReLU` is the identity on the nonnegative reals. -/
@[blueprint "lem:relu-of-nonneg"
  (statement := /-- If $z\ge0$ then $\operatorname{ReLU}(z)=z$. -/)]
theorem relu_of_nonneg {z : ℝ} (h : 0 ≤ z) : relu z = z := max_eq_left h

/-- `ReLU` vanishes on the nonpositive reals. -/
@[blueprint "lem:relu-of-nonpos"
  (statement := /-- If $z\le0$ then $\operatorname{ReLU}(z)=0$. -/)]
theorem relu_of_nonpos {z : ℝ} (h : z ≤ 0) : relu z = 0 := max_eq_right h

/-- `clip` maps `z ≤ 1/4` to `0`. -/
@[blueprint "lem:clip-of-le"
  (statement := /-- If $z\le\tfrac14$ then $\operatorname{clip}(z)=0$. -/)]
theorem clip_of_le {z : ℝ} (h : z ≤ 1 / 4) : clip z = 0 := by
  unfold clip
  rw [relu_of_nonpos (by linarith), relu_of_nonpos (by linarith), sub_zero]

/-- `clip` maps `z ≥ 3/4` to `1`. -/
@[blueprint "lem:clip-of-ge"
  (statement := /-- If $z\ge\tfrac34$ then $\operatorname{clip}(z)=1$. -/)]
theorem clip_of_ge {z : ℝ} (h : 3 / 4 ≤ z) : clip z = 1 := by
  unfold clip
  rw [relu_of_nonneg (by linarith), relu_of_nonneg (by linarith)]
  ring

/-- `clip` is nonnegative. -/
@[blueprint "lem:clip-nonneg"
  (statement := /-- For every real $z$, $\operatorname{clip}(z)\ge0$. -/)]
theorem clip_nonneg (z : ℝ) : 0 ≤ clip z := by
  unfold clip relu
  rcases le_total (2 * z - 3 / 2) 0 with h | h
  · rw [max_eq_right h, sub_zero]
    exact le_max_right _ _
  · rw [max_eq_left h, max_eq_left (by linarith)]
    linarith

/-- `clip` is at most `1`. -/
@[blueprint "lem:clip-le-one"
  (statement := /-- For every real $z$, $\operatorname{clip}(z)\le1$. -/)]
theorem clip_le_one (z : ℝ) : clip z ≤ 1 := by
  unfold clip relu
  rcases le_total (2 * z - 1 / 2) 0 with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]
    norm_num
  · rw [max_eq_left h]
    have := le_max_left (2 * z - 3 / 2) 0
    linarith

/-- The gadget `clip (ReLU (2 - n) - ReLU (1 - n))` is `1` when `n` is within `1/4` of `1`. -/
@[blueprint "lem:clip-gadget-of-one"
  (statement := /-- If $|n-1|\le\tfrac14$ then
  $\operatorname{clip}\bigl(\operatorname{ReLU}(2-n)-\operatorname{ReLU}(1-n)\bigr)=1$. -/)]
theorem clip_gadget_of_one {n : ℝ} (h : |n - 1| ≤ 1 / 4) :
    clip (relu (2 - n) - relu (1 - n)) = 1 := by
  rw [abs_le] at h
  apply clip_of_ge
  rw [relu_of_nonneg (by linarith : 0 ≤ 2 - n)]
  unfold relu
  rcases le_total (1 - n) 0 with h1 | h1
  · rw [max_eq_right h1]
    linarith
  · rw [max_eq_left h1]
    linarith

/-- The gadget `clip (ReLU (2 - n) - ReLU (1 - n))` is `0` when `n ≥ 2 - 1/4`. -/
@[blueprint "lem:clip-gadget-of-two-le"
  (statement := /-- If $n\ge2-\tfrac14$ then
  $\operatorname{clip}\bigl(\operatorname{ReLU}(2-n)-\operatorname{ReLU}(1-n)\bigr)=0$. -/)]
theorem clip_gadget_of_two_le {n : ℝ} (h : 2 - 1 / 4 ≤ n) :
    clip (relu (2 - n) - relu (1 - n)) = 0 := by
  apply clip_of_le
  rw [relu_of_nonpos (by linarith : 1 - n ≤ 0)]
  unfold relu
  rcases le_total (2 - n) 0 with h1 | h1
  · rw [max_eq_right h1]
    norm_num
  · rw [max_eq_left h1]
    linarith

/-- The mark gadget `clip (ReLU (c + clip q - 1))` is `1` for `c = 1` and `q ≥ 3/4`. -/
@[blueprint "lem:mark-gadget-of-ge"
  (statement := /-- The mark gadget
  $\operatorname{clip}\bigl(\operatorname{ReLU}(c+\operatorname{clip}(q)-1)\bigr)$ equals
  $1$ for $c=1$ and $q\ge\tfrac34$. -/)]
theorem mark_gadget_of_ge {q : ℝ} (h : 3 / 4 ≤ q) : clip (relu (1 + clip q - 1)) = 1 := by
  rw [clip_of_ge h, add_sub_cancel_right, relu_of_nonneg zero_le_one]
  exact clip_of_ge (by norm_num)

/-- The mark gadget `clip (ReLU (c + clip q - 1))` is `0` for `c = 1` and `q ≤ 1/4`. -/
@[blueprint "lem:mark-gadget-of-le"
  (statement := /-- The mark gadget
  $\operatorname{clip}\bigl(\operatorname{ReLU}(c+\operatorname{clip}(q)-1)\bigr)$ equals
  $0$ for $c=1$ and $q\le\tfrac14$. -/)]
theorem mark_gadget_of_le {q : ℝ} (h : q ≤ 1 / 4) : clip (relu (1 + clip q - 1)) = 0 := by
  rw [clip_of_le h, add_zero, sub_self, relu_of_nonneg le_rfl]
  exact clip_of_le (by norm_num)

/-- The mark gadget `clip (ReLU (c + clip q - 1))` is `0` for `c = 0`. -/
@[blueprint "lem:mark-gadget-of-zero"
  (statement := /-- The mark gadget
  $\operatorname{clip}\bigl(\operatorname{ReLU}(c+\operatorname{clip}(q)-1)\bigr)$ equals
  $0$ for $c=0$ and every real $q$. -/)]
theorem mark_gadget_of_zero (q : ℝ) : clip (relu (0 + clip q - 1)) = 0 := by
  rw [relu_of_nonpos (by linarith [clip_le_one q])]
  exact clip_of_le (by norm_num)

/-! ## The binary encoding -/

section Encode

variable {C : Type*} {N : ℕ} {E : Set (C × Fin N)} {i : C} {k : Fin N}

/-- The encoding of an excluded digit is `0`. -/
@[blueprint "lem:encode-of-mem"
  (statement := /-- If $(i,k)\in E$ (the digit $k$ is excluded from the cell $i$), the
  encoding $c$ of the state $E$ has $c_i[k]=0$. -/)]
theorem encode_of_mem (h : (i, k) ∈ E) : encode E i k = 0 := by
  simp [encode, h]

/-- The encoding of a candidate is `1`. -/
@[blueprint "lem:encode-of-not-mem"
  (statement := /-- If $(i,k)\notin E$ (the digit $k$ is a candidate of the cell $i$), the
  encoding $c$ of the state $E$ has $c_i[k]=1$. -/)]
theorem encode_of_not_mem (h : (i, k) ∉ E) : encode E i k = 1 := by
  simp [encode, h]

/-- The entries of the encoding lie in `[0, 1]`. -/
@[blueprint "lem:encode-mem-icc"
  (statement := /-- The entries of the encoding $c$ of a state $E$ lie in $[0,1]$:
  $0\le c_i[k]\le1$ for every cell $i$ and every digit $k$. -/)]
theorem encode_mem_Icc (E : Set (C × Fin N)) (i : C) (k : Fin N) :
    0 ≤ encode E i k ∧ encode E i k ≤ 1 := by
  by_cases h : (i, k) ∈ E
  · rw [encode_of_mem h]
    norm_num
  · rw [encode_of_not_mem h]
    norm_num

/-- The preprocessing keeps the candidate of a cell with a single candidate. -/
@[blueprint "lem:pre-encode-of-single"
  (statement := /-- Let $c$ be the encoding of a state $E$ and
  $d_i=\operatorname{ReLU}\bigl(c_i-(\mathbf 1^\top c_i-1)\mathbf 1\bigr)$ its
  preprocessing. If the cell $i$ has the single candidate $k$ in $E$, then $d_i[k]=1$. -/)]
theorem pre_encode_of_single (h : cands E i = {k}) : pre (encode E) i k = 1 := by
  have hmem : ∀ k', (i, k') ∉ E ↔ k' = k := fun k' => Set.ext_iff.mp h k'
  have hsum : ∑ k', encode E i k' = 1 := by
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · exact encode_of_not_mem ((hmem k).mpr rfl)
    · intro k' _ hk'
      exact encode_of_mem (by_contra fun hc => hk' ((hmem k').mp hc))
  unfold pre
  rw [hsum, encode_of_not_mem ((hmem k).mpr rfl), sub_self, sub_zero]
  exact relu_of_nonneg zero_le_one

/-- The preprocessing clears every entry that is not the single candidate of its cell,
provided that the cell has a candidate. -/
@[blueprint "lem:pre-encode-of-not-single"
  (statement := /-- Let $c$ be the encoding of a state $E$ and $d$ its preprocessing. If
  the cell $i$ has a candidate in $E$ and its set of candidates in $E$ is not $\{k\}$,
  then $d_i[k]=0$. -/)]
theorem pre_encode_of_not_single {k₀ : Fin N} (h₀ : k₀ ∈ cands E i) (h : cands E i ≠ {k}) :
    pre (encode E) i k = 0 := by
  apply relu_of_nonpos
  by_cases hk : (i, k) ∈ E
  · have hle : encode E i k₀ ≤ ∑ k', encode E i k' :=
      Finset.single_le_sum (fun k' _ => (encode_mem_Icc E i k').1) (Finset.mem_univ k₀)
    rw [encode_of_not_mem h₀] at hle
    rw [encode_of_mem hk]
    linarith
  · obtain ⟨d, hdk, hd⟩ : ∃ d, d ≠ k ∧ (i, d) ∉ E := by
      by_contra hc
      push Not at hc
      refine h (Set.ext fun d => ⟨fun hd => ?_, fun hd => ?_⟩)
      · exact by_contra fun hdk => hd (hc d hdk)
      · rw [Set.mem_singleton_iff.mp hd]
        exact hk
    have hle : encode E i k + encode E i d ≤ ∑ k', encode E i k' := by
      rw [← Finset.sum_pair hdk.symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun k' _ _ => (encode_mem_Icc E i k').1)
    rw [encode_of_not_mem hk, encode_of_not_mem hd] at hle
    rw [encode_of_not_mem hk]
    linarith

end Encode

namespace UnitSystem

variable {C κ B : Type*} {N : ℕ} (S : UnitSystem C κ B N) {β : ℝ}

/-! ## One softmax head -/

/-- Every unit has exactly `N` cells. -/
@[blueprint "lem:card-unit"
  (statement := /-- In a unit system with finitely many cells, the unit of every kind $u$
  that contains a cell $i$ has exactly $N$ cells. -/)]
theorem card_unit [Fintype C] [DecidableEq B] (u : κ) (i : C) :
    (Finset.univ.filter (fun j : C => S.unit u j = S.unit u i)).card = N := by
  have h := S.unit_card u i
  rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h

/-- The complement of a unit has `|C| - N` cells. -/
@[blueprint "lem:card-unit-compl"
  (statement := /-- For every kind of unit $u$ and every cell $i$, exactly $|C|-N$ cells
  lie outside the unit of kind $u$ that contains $i$ (for Sudoku, $N^2-N$ cells). -/)]
theorem card_unit_compl [Fintype C] [DecidableEq B] (u : κ) (i : C) :
    ((Finset.univ.filter (fun j : C => ¬ S.unit u j = S.unit u i)).card : ℝ)
      = (Fintype.card C : ℝ) - N := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset C))
    (fun j : C => S.unit u j = S.unit u i)
  rw [S.card_unit u, Finset.card_univ] at h
  have h2 : ((N + (Finset.univ.filter (fun j : C => ¬ S.unit u j = S.unit u i)).card
      : ℕ) : ℝ) = ((Fintype.card C : ℕ) : ℝ) := by rw [h]
  push_cast at h2
  linarith

/-- The logit of a head is `β` on the unit of the query token and `0` outside. -/
@[blueprint "lem:logit-eq"
  (statement := /-- For $\beta\ge0$, the logit of head $u$ for the pair $(i,j)$ is $\beta$
  if $j$ lies in the unit of kind $u$ that contains $i$, and $0$ otherwise. -/)]
theorem logit_eq [Fintype B] [DecidableEq B] (hβ : 0 ≤ β) (u : κ) (i j : C) :
    S.logit β u i j = if S.unit u j = S.unit u i then β else 0 := by
  unfold logit posCode
  have h : ∀ b : B,
      (Real.sqrt β * (if S.unit u i = b then 1 else 0))
          * (Real.sqrt β * (if S.unit u j = b then 1 else 0))
        = if S.unit u i = b then (if S.unit u j = b then β else 0) else 0 := by
    intro b
    split_ifs <;> simp [Real.mul_self_sqrt hβ]
  simp_rw [h]
  rw [Finset.sum_ite_eq]
  simp

/-- The normalizer of the softmax: `N` tokens with logit `β` and `|C| - N` with logit `0`. -/
@[blueprint "lem:sum-exp-logit"
  (statement := /-- For $\beta\ge0$, the normalizer of the softmax of head $u$ at token
  $i$, the sum over all tokens $j$ of the exponential of the logit of the pair $(i,j)$,
  equals $Ne^\beta+|C|-N$ (for Sudoku, $Ne^\beta+N^2-N$). -/)]
theorem sum_exp_logit [Fintype C] [Fintype B] [DecidableEq B] (hβ : 0 ≤ β) (u : κ) (i : C) :
    ∑ j, Real.exp (S.logit β u i j)
      = (N : ℝ) * Real.exp β + ((Fintype.card C : ℝ) - N) := by
  have h : ∀ j, Real.exp (S.logit β u i j)
      = if S.unit u j = S.unit u i then Real.exp β else 1 := by
    intro j
    rw [S.logit_eq hβ]
    split_ifs <;> simp
  simp_rw [h]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, S.card_unit u, nsmul_eq_mul,
    nsmul_eq_mul, S.card_unit_compl u i, mul_one]

/-- **Precision of one head, sharp form.** For values in `[0, 1]`, `N` times the output of
head `u` differs from the sum of the values over the unit by at most `(|C| - N) e^{-β}`. -/
@[blueprint "lem:attn-precision-sharp"
  (statement := /-- For finite $\beta\ge0$ and values in $[0,1]$, $N$ times the output of a
  head differs from the sum over the unit by at most $(|C|-N)e^{-\beta}$, where $|C|$ is
  the number of tokens (for Sudoku, $(N^2-N)e^{-\beta}$). -/)]
theorem attn_precision_sharp [Fintype C] [Fintype B] [DecidableEq B] (hβ : 0 ≤ β)
    (v : Tokens C N) (hv : ∀ j k, 0 ≤ v j k ∧ v j k ≤ 1) (u : κ) (i : C) (k : Fin N) :
    |(N : ℝ) * S.attn β u v i k
        - ∑ j ∈ Finset.univ.filter (fun j => S.unit u j = S.unit u i), v j k|
      ≤ ((Fintype.card C : ℝ) - N) * Real.exp (-β) := by
  /-- Step 1: there is a digit, so $N\ge1$. Write $A$ for the sum of the values over
  the unit of $i$ ($N$ cells) and $B$ for the sum over its complement ($|C|-N$ cells).
  Then $0\le A\le N$ and $0\le B\le|C|-N$. -/
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast k.pos
  have hA0 : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j => S.unit u j = S.unit u i), v j k :=
    Finset.sum_nonneg fun j _ => (hv j k).1
  have hA1 : ∑ j ∈ Finset.univ.filter (fun j => S.unit u j = S.unit u i), v j k ≤ N := by
    calc ∑ j ∈ Finset.univ.filter (fun j => S.unit u j = S.unit u i), v j k
        ≤ ∑ j ∈ Finset.univ.filter (fun j : C => S.unit u j = S.unit u i), (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => (hv j k).2
      _ = N := by rw [Finset.sum_const, S.card_unit u, nsmul_eq_mul, mul_one]
  have hB0 : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j => ¬ S.unit u j = S.unit u i), v j k :=
    Finset.sum_nonneg fun j _ => (hv j k).1
  have hB1 : ∑ j ∈ Finset.univ.filter (fun j => ¬ S.unit u j = S.unit u i), v j k
      ≤ (Fintype.card C : ℝ) - N := by
    calc ∑ j ∈ Finset.univ.filter (fun j => ¬ S.unit u j = S.unit u i), v j k
        ≤ ∑ j ∈ Finset.univ.filter (fun j : C => ¬ S.unit u j = S.unit u i), (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => (hv j k).2
      _ = (Fintype.card C : ℝ) - N := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, S.card_unit_compl u i]
  /-- Step 2: the logit is $\beta$ on the unit and $0$ outside, so the head output is
  $(e^\beta A+B)/Z$ with $Z=Ne^\beta+|C|-N$. -/
  have hattn : S.attn β u v i k
      = (Real.exp β * ∑ j ∈ Finset.univ.filter (fun j => S.unit u j = S.unit u i), v j k
          + ∑ j ∈ Finset.univ.filter (fun j => ¬ S.unit u j = S.unit u i), v j k)
        / ((N : ℝ) * Real.exp β + ((Fintype.card C : ℝ) - N)) := by
    unfold attn attnWeight
    rw [S.sum_exp_logit hβ, add_div, Finset.mul_sum, Finset.sum_div,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => S.unit u j = S.unit u i)]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [S.logit_eq hβ, ite_eq_left (Finset.mem_filter.mp hj).2]
      ring
    · rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [S.logit_eq hβ, ite_eq_right (Finset.mem_filter.mp hj).2, Real.exp_zero]
      ring
  rw [hattn]
  set A := ∑ j ∈ Finset.univ.filter (fun j => S.unit u j = S.unit u i), v j k
  set B := ∑ j ∈ Finset.univ.filter (fun j => ¬ S.unit u j = S.unit u i), v j k
  have he : 0 < Real.exp β := Real.exp_pos β
  have hMN : (0 : ℝ) ≤ (Fintype.card C : ℝ) - N := hB0.trans hB1
  have hZ : 0 < (N : ℝ) * Real.exp β + ((Fintype.card C : ℝ) - N) := by
    have := mul_pos (by linarith : (0 : ℝ) < N) he
    linarith
  /-- Step 3: therefore $N\cdot\mathrm{attn}-A=\bigl(NB-(|C|-N)A\bigr)/Z$. -/
  have hrw : (N : ℝ) * ((Real.exp β * A + B)
        / ((N : ℝ) * Real.exp β + ((Fintype.card C : ℝ) - N))) - A
      = ((N : ℝ) * B - ((Fintype.card C : ℝ) - N) * A)
        / ((N : ℝ) * Real.exp β + ((Fintype.card C : ℝ) - N)) := by
    field_simp
    ring
  /-- Step 4: the numerator is at most $N(|C|-N)$ in absolute value, since both $NB$ and
  $(|C|-N)A$ lie in $[0,N(|C|-N)]$. -/
  have hnum : |(N : ℝ) * B - ((Fintype.card C : ℝ) - N) * A|
      ≤ (N : ℝ) * ((Fintype.card C : ℝ) - N) := by
    rw [abs_le]
    constructor
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ N) hB0, mul_le_mul_of_nonneg_left hA1 hMN]
    · nlinarith [mul_le_mul_of_nonneg_left hB1 (by linarith : (0 : ℝ) ≤ N), mul_nonneg hMN hA0]
  /-- Step 5: $N(|C|-N)\le(|C|-N)e^{-\beta}Z$, because $Z\ge Ne^\beta$. -/
  have hfin : (N : ℝ) * ((Fintype.card C : ℝ) - N)
      ≤ ((Fintype.card C : ℝ) - N) * (Real.exp β)⁻¹
        * ((N : ℝ) * Real.exp β + ((Fintype.card C : ℝ) - N)) := by
    have hmul : (Real.exp β)⁻¹ * Real.exp β = 1 := inv_mul_cancel₀ he.ne'
    have hexp : ((Fintype.card C : ℝ) - N) * (Real.exp β)⁻¹
          * ((N : ℝ) * Real.exp β + ((Fintype.card C : ℝ) - N))
        = (N : ℝ) * ((Fintype.card C : ℝ) - N) * ((Real.exp β)⁻¹ * Real.exp β)
          + ((Fintype.card C : ℝ) - N) ^ 2 * (Real.exp β)⁻¹ := by ring
    have h1 : 0 ≤ ((Fintype.card C : ℝ) - N) ^ 2 * (Real.exp β)⁻¹ := by positivity
    rw [hexp, hmul]
    linarith
  rw [hrw, abs_div, abs_of_pos hZ, div_le_iff₀ hZ, Real.exp_neg]
  exact hnum.trans hfin

/-- **Precision of one head.** For values in `[0, 1]`, `N` times the output of head `u`
differs from the sum of the values over the unit by at most `2 |C| e^{-β}` (for Sudoku,
`2 N² e^{-β}`). -/
@[blueprint "lem:attn-precision"
  (statement := /-- For finite $\beta$ and values in $[0,1]$, $N$ times the output of a
  head differs from the sum over the unit by at most $2|C|e^{-\beta}$, where $|C|$ is the
  number of tokens (for Sudoku, $2N^2e^{-\beta}$). -/)]
theorem attn_precision [Fintype C] [Fintype B] [DecidableEq B] (hβ : 0 ≤ β)
    (v : Tokens C N) (hv : ∀ j k, 0 ≤ v j k ∧ v j k ≤ 1) (u : κ) (i : C) (k : Fin N) :
    |(N : ℝ) * S.attn β u v i k
        - ∑ j ∈ Finset.univ.filter (fun j => S.unit u j = S.unit u i), v j k|
      ≤ 2 * (Fintype.card C : ℝ) * Real.exp (-β) := by
  /-- By the sharp bound of Lemma~\ref{lem:attn-precision-sharp} and
  $|C|-N\le2|C|$. -/
  refine (S.attn_precision_sharp hβ v hv u i k).trans ?_
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hC : (0 : ℝ) ≤ Fintype.card C := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- With `β ≥ log (4 |κ| |C|)` the error of one head is at most `1 / (4 |κ|)` (for Sudoku,
`1/12`). -/
@[blueprint "lem:attn-close"
  (statement := /-- If $\beta\ge\log(4|\kappa||C|)$ and the values lie in $[0,1]$, $N$
  times the output of a head differs from the sum of the values over the unit by at most
  $\tfrac1{4|\kappa|}$ (for Sudoku: $\tfrac1{12}$ if $\beta\ge\log(12N^2)$). -/)]
theorem attn_close [Fintype C] [Fintype κ] [Fintype B] [DecidableEq B]
    (hβ : Real.log (4 * (Fintype.card κ : ℝ) * (Fintype.card C : ℝ)) ≤ β) (v : Tokens C N)
    (hv : ∀ j k, 0 ≤ v j k ∧ v j k ≤ 1) (u : κ) (i : C) (k : Fin N) :
    |(N : ℝ) * S.attn β u v i k
        - ∑ j ∈ Finset.univ.filter (fun j => S.unit u j = S.unit u i), v j k|
      ≤ 1 / (4 * (Fintype.card κ : ℝ)) := by
  /-- Step 1: there are a head and a token, so $|\kappa|\ge1$ and $|C|\ge1$; hence
  $\beta\ge0$ and $e^\beta\ge4|\kappa||C|$. -/
  have hK : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨u⟩
  have hC : (1 : ℝ) ≤ Fintype.card C := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hKC : (1 : ℝ) ≤ (Fintype.card κ : ℝ) * (Fintype.card C : ℝ) :=
    one_le_mul_of_one_le_of_one_le hK hC
  have hpos : (0 : ℝ) < 4 * (Fintype.card κ : ℝ) * (Fintype.card C : ℝ) := by linarith
  have hβ0 : 0 ≤ β := (Real.log_nonneg (by linarith)).trans hβ
  have hexp : 4 * (Fintype.card κ : ℝ) * (Fintype.card C : ℝ) ≤ Real.exp β := by
    calc 4 * (Fintype.card κ : ℝ) * (Fintype.card C : ℝ)
        = Real.exp (Real.log (4 * (Fintype.card κ : ℝ) * (Fintype.card C : ℝ))) :=
          (Real.exp_log hpos).symm
      _ ≤ Real.exp β := Real.exp_le_exp.mpr hβ
  /-- Step 2: by the sharp bound of Lemma~\ref{lem:attn-precision-sharp}, the error is at
  most $(|C|-N)e^{-\beta}\le|C|/(4|\kappa||C|)=\tfrac1{4|\kappa|}$. -/
  refine (S.attn_precision_sharp hβ0 v hv u i k).trans ?_
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos β) (by linarith)]
  nlinarith [mul_nonneg hN (by linarith : (0 : ℝ) ≤ 4 * (Fintype.card κ : ℝ))]

/-- With `β ≥ log (4 |κ| |C|)` the error of one head is at most `1/4`. -/
@[blueprint "lem:attn-close-quarter"
  (statement := /-- If $\beta\ge\log(4|\kappa||C|)$ and the values lie in $[0,1]$, $N$
  times the output of a head differs from the sum of the values over the unit by at most
  $\tfrac14$. -/)]
theorem attn_close_quarter [Fintype C] [Fintype κ] [Fintype B] [DecidableEq B]
    (hβ : Real.log (4 * (Fintype.card κ : ℝ) * (Fintype.card C : ℝ)) ≤ β) (v : Tokens C N)
    (hv : ∀ j k, 0 ≤ v j k ∧ v j k ≤ 1) (u : κ) (i : C) (k : Fin N) :
    |(N : ℝ) * S.attn β u v i k
        - ∑ j ∈ Finset.univ.filter (fun j => S.unit u j = S.unit u i), v j k| ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨u⟩
  exact (S.attn_close hβ v hv u i k).trans
    (one_div_le_one_div_of_le (by norm_num) (by linarith))

variable [Fintype C] [Fintype κ] [Fintype B] [DecidableEq B]

/-- With `β ≥ log (4 |κ| |C|)` the error of the sum of all heads is at most `1/4`. -/
@[blueprint "lem:attn-three-close"
  (statement := /-- If $\beta\ge\log(4|\kappa||C|)$ and the values lie in $[0,1]$, $N$
  times the sum of the outputs of the $|\kappa|$ heads at a token $i$ differs from the sum
  of the values over the units of $i$ (the unit sums added over the kinds; for Sudoku,
  over the row, the column and the box of $i$) by at most $\tfrac14$. -/)]
theorem attn_three_close
    (hβ : Real.log (4 * (Fintype.card κ : ℝ) * (Fintype.card C : ℝ)) ≤ β) (v : Tokens C N)
    (hv : ∀ j k, 0 ≤ v j k ∧ v j k ≤ 1) (i : C) (k : Fin N) :
    |(N : ℝ) * ∑ u, S.attn β u v i k
        - ∑ u, ∑ j ∈ Finset.univ.filter (fun j => S.unit u j = S.unit u i), v j k|
      ≤ 1 / 4 := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc |∑ u, ((N : ℝ) * S.attn β u v i k
          - ∑ j ∈ Finset.univ.filter (fun j => S.unit u j = S.unit u i), v j k)|
      ≤ ∑ u, |(N : ℝ) * S.attn β u v i k
          - ∑ j ∈ Finset.univ.filter (fun j => S.unit u j = S.unit u i), v j k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _u : κ, (1 / (4 * (Fintype.card κ : ℝ))) :=
        Finset.sum_le_sum fun u _ => S.attn_close hβ v hv u i k
    _ ≤ 1 / 4 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rcases Nat.eq_zero_or_pos (Fintype.card κ) with h | h
        · rw [h]
          norm_num
        · have hK : (0 : ℝ) < Fintype.card κ := by exact_mod_cast h
          have heq : (Fintype.card κ : ℝ) * (1 / (4 * (Fintype.card κ : ℝ))) = 1 / 4 := by
            field_simp
          exact heq.le

/-! ## Attention 1: elimination -/

omit [Fintype B] in
/-- The sum over the units of a cell minus `|κ|` times its own value is the sum over its
peers, counted once for every shared unit. -/
@[blueprint "lem:sum-unit-sub"
  (statement := /-- For values $v$, a cell $i$ and a digit $k$,
  $\sum_u\sum_{j\in u(i)}v_j[k]-|\kappa|\,v_i[k]=\sum_u\sum_{j\in u(i)\setminus\{i\}}v_j[k]$,
  where $u$ ranges over the $|\kappa|$ kinds of units and $u(i)$ is the unit of kind $u$
  that contains $i$: the right-hand side counts every peer of $i$ once for every shared
  unit. -/)]
theorem sum_unit_sub [DecidableEq C] (v : Tokens C N) (i : C) (k : Fin N) :
    ∑ u, ∑ j ∈ Finset.univ.filter (fun j => S.unit u j = S.unit u i), v j k
        - (Fintype.card κ : ℝ) * v i k
      = ∑ u, ∑ j ∈ (Finset.univ.filter (fun j => S.unit u j = S.unit u i)).erase i,
          v j k := by
  have h : ∀ u, ∑ j ∈ Finset.univ.filter (fun j => S.unit u j = S.unit u i), v j k
      = v i k + ∑ j ∈ (Finset.univ.filter (fun j => S.unit u j = S.unit u i)).erase i,
          v j k :=
    fun u => (Finset.add_sum_erase _ _ (by simp)).symm
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Attention 1 with its MLPs executes elimination on the binary states in which every cell
has a candidate (in particular on the sound states). -/
@[blueprint "lem:elim-layer"
  (statement := /-- If $\beta\ge\log(4|\kappa||C|)$ (for Sudoku, $\log(12N^2)$), attention 1
  with its MLPs executes $\mathsf E$ exactly on the encoding of every state in which every
  cell keeps a candidate (in particular, of every sound state). -/)]
theorem elimLayer_encode
    (hβ : Real.log (4 * (Fintype.card κ : ℝ) * (Fintype.card C : ℝ)) ≤ β)
    {E : Set (C × Fin N)} (hE : ∀ c, (cands E c).Nonempty) :
    S.elimLayer β (encode E) = encode (S.elim E) := by
  classical
  funext i k
  /-- Step 1: every cell keeps a candidate, so $d=\mathrm{pre}(c)$ is the indicator of the
  decided cells: $d_j[k]=1$ if $k$ is the only candidate of $j$, and $d_j[k]=0$
  otherwise. -/
  have hd1 : ∀ j k, cands E j = {k} → pre (encode E) j k = 1 :=
    fun j k h => pre_encode_of_single h
  have hd0 : ∀ j k, cands E j ≠ {k} → pre (encode E) j k = 0 :=
    fun j k h => pre_encode_of_not_single (hE j).some_mem h
  have hd : ∀ j k, 0 ≤ pre (encode E) j k ∧ pre (encode E) j k ≤ 1 := by
    intro j k
    by_cases h : cands E j = {k}
    · rw [hd1 j k h]
      norm_num
    · rw [hd0 j k h]
      norm_num
  /-- Step 2: $S_i[k]$ is within $|\kappa|\cdot\frac1{4|\kappa|}=\frac14$ of the number of
  peers of $i$ decided on $k$ (a peer is counted once for every unit that it shares with
  $i$). -/
  have hS := abs_le.mp (S.attn_three_close hβ (pre (encode E)) hd i k)
  have hT := S.sum_unit_sub (pre (encode E)) i k
  /-- Step 3: if $(i,k)\in\mathsf E(E)$ the new entry is $0$: either $c_i[k]=0$ already,
  or a peer is decided on $k$, so that $S_i[k]\ge\frac34$ and
  $\operatorname{clip}(S_i[k])=1$. -/
  have hin : (i, k) ∈ S.elim E → S.elimLayer β (encode E) i k = 0 := by
    intro hmem
    unfold elimLayer
    rcases hmem with hmem | ⟨c', ⟨hne, u, hu⟩, hc'⟩
    · have h0 := clip_nonneg ((N : ℝ) * ∑ u, S.attn β u (pre (encode E)) i k
        - (Fintype.card κ : ℝ) * pre (encode E) i k)
      rw [encode_of_mem hmem, relu_of_nonpos (by linarith)]
      exact clip_of_le (by norm_num)
    · have hge : 1 ≤ ∑ u, ∑ j ∈ (Finset.univ.filter
          (fun j => S.unit u j = S.unit u i)).erase i, pre (encode E) j k := by
        calc (1 : ℝ) = pre (encode E) c' k := (hd1 c' k hc').symm
          _ ≤ ∑ j ∈ (Finset.univ.filter (fun j => S.unit u j = S.unit u i)).erase i,
                pre (encode E) j k :=
              Finset.single_le_sum (fun j _ => (hd j k).1) (by simp [hne, hu])
          _ ≤ ∑ u, ∑ j ∈ (Finset.univ.filter (fun j => S.unit u j = S.unit u i)).erase i,
                pre (encode E) j k :=
              Finset.single_le_sum (f := fun u => ∑ j ∈ (Finset.univ.filter
                (fun j => S.unit u j = S.unit u i)).erase i, pre (encode E) j k)
                (fun u _ => Finset.sum_nonneg fun j _ => (hd j k).1) (Finset.mem_univ u)
      have h1 : clip ((N : ℝ) * ∑ u, S.attn β u (pre (encode E)) i k
          - (Fintype.card κ : ℝ) * pre (encode E) i k) = 1 := clip_of_ge (by linarith)
      rw [h1, relu_of_nonpos (by linarith [(encode_mem_Icc E i k).2])]
      exact clip_of_le (by norm_num)
  /-- Step 4: if $(i,k)\notin\mathsf E(E)$ then $c_i[k]=1$ and no peer is decided on $k$,
  so that $S_i[k]\le\frac14$, $\operatorname{clip}(S_i[k])=0$ and the entry is kept. -/
  have hout : (i, k) ∉ S.elim E → S.elimLayer β (encode E) i k = 1 := by
    intro hmem
    unfold elimLayer
    have hik : (i, k) ∉ E := fun h => hmem (Or.inl h)
    have hzero : ∑ u, ∑ j ∈ (Finset.univ.filter
        (fun j => S.unit u j = S.unit u i)).erase i, pre (encode E) j k = 0 := by
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_erase, Finset.mem_filter] at hj
      exact hd0 j k fun hc => hmem (Or.inr ⟨j, ⟨hj.1, u, hj.2.2⟩, hc⟩)
    have h0 : clip ((N : ℝ) * ∑ u, S.attn β u (pre (encode E)) i k
        - (Fintype.card κ : ℝ) * pre (encode E) i k) = 0 := clip_of_le (by linarith)
    rw [h0, encode_of_not_mem hik, sub_zero, relu_of_nonneg zero_le_one]
    exact clip_of_ge (by norm_num)
  by_cases hmem : (i, k) ∈ S.elim E
  · rw [hin hmem, encode_of_mem hmem]
  · rw [hout hmem, encode_of_not_mem hmem]

/-! ## Attention 2: hidden single -/

omit [Fintype κ] [Fintype B] in
/-- If `i` is the only cell of its unit `u` that can take `k`, the sum of the encoding over
the unit is `1`. -/
@[blueprint "lem:sum-unit-encode-of-single"
  (statement := /-- Let $c$ be the encoding of a state $E$ and $u(i)$ the unit of kind $u$
  that contains the cell $i$. If $i$ is the only cell of $u(i)$ that has the candidate $k$
  in $E$, then $\sum_{j\in u(i)}c_j[k]=1$. -/)]
theorem sum_unit_encode_of_single {E : Set (C × Fin N)} {u : κ} {i : C} {k : Fin N}
    (h : {c' | S.unit u c' = S.unit u i ∧ k ∈ cands E c'} = {i}) :
    ∑ j ∈ Finset.univ.filter (fun j => S.unit u j = S.unit u i), encode E j k = 1 := by
  have hmem : ∀ j, (S.unit u j = S.unit u i ∧ (j, k) ∉ E) ↔ j = i :=
    fun j => Set.ext_iff.mp h j
  rw [Finset.sum_eq_single_of_mem i (by simp)]
  · exact encode_of_not_mem ((hmem i).mpr rfl).2
  · intro j hj hji
    exact encode_of_mem
      (by_contra fun hc => hji ((hmem j).mp ⟨(Finset.mem_filter.mp hj).2, hc⟩))

omit [Fintype κ] [Fintype B] in
/-- If `k` is a candidate of `i` and `i` is not the only cell of its unit `u` that can take
`k`, the sum of the encoding over the unit is at least `2`. -/
@[blueprint "lem:two-le-sum-unit-encode"
  (statement := /-- Let $c$ be the encoding of a state $E$ and $u(i)$ the unit of kind $u$
  that contains the cell $i$. If $k$ is a candidate of $i$ in $E$ and $i$ is not the only
  cell of $u(i)$ that has the candidate $k$ in $E$, then $\sum_{j\in u(i)}c_j[k]\ge2$. -/)]
theorem two_le_sum_unit_encode {E : Set (C × Fin N)} {u : κ} {i : C} {k : Fin N}
    (hik : (i, k) ∉ E) (h : {c' | S.unit u c' = S.unit u i ∧ k ∈ cands E c'} ≠ {i}) :
    2 ≤ ∑ j ∈ Finset.univ.filter (fun j => S.unit u j = S.unit u i), encode E j k := by
  classical
  obtain ⟨j, hji, hju, hjk⟩ : ∃ j, j ≠ i ∧ S.unit u j = S.unit u i ∧ (j, k) ∉ E := by
    by_contra hc
    push Not at hc
    refine h (Set.ext fun j => ⟨fun hj => ?_, fun hj => ?_⟩)
    · exact by_contra fun hji => hj.2 (hc j hji hj.1)
    · rw [Set.mem_singleton_iff.mp hj]
      exact ⟨rfl, hik⟩
  have hle : encode E i k + encode E j k
      ≤ ∑ j ∈ Finset.univ.filter (fun j => S.unit u j = S.unit u i), encode E j k := by
    rw [← Finset.sum_pair (f := fun y => encode E y k) hji.symm]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_)
      (fun y _ _ => (encode_mem_Icc E y k).1)
    rcases Finset.mem_insert.mp hy with rfl | hy
    · simp
    · rw [Finset.mem_singleton.mp hy]
      simp [hju]
  rw [encode_of_not_mem hik, encode_of_not_mem hjk] at hle
  linarith

/-- The mark of attention 2 is `1` at a digit that has the cell as its only cell left in
some unit. -/
@[blueprint "lem:hid-mark-encode-of-single"
  (statement := /-- Let $\beta\ge\log(4|\kappa||C|)$ and let $g$ be the mark of attention 2
  on the encoding of a state $E$. If $i$ is the only cell of one of its units that has
  the candidate $k$ in $E$, then $g_i[k]=1$. -/)]
theorem hidMark_encode_of_single
    (hβ : Real.log (4 * (Fintype.card κ : ℝ) * (Fintype.card C : ℝ)) ≤ β)
    {E : Set (C × Fin N)} {i : C} {k : Fin N}
    (h : ∃ u, {c' | S.unit u c' = S.unit u i ∧ k ∈ cands E c'} = {i}) :
    S.hidMark β (encode E) i k = 1 := by
  obtain ⟨u₀, hu₀⟩ := h
  have hik : (i, k) ∉ E := by
    have hi : i ∈ {c' | S.unit u₀ c' = S.unit u₀ i ∧ k ∈ cands E c'} := by
      rw [hu₀]
      rfl
    exact hi.2
  have h1 : clip (relu (2 - (N : ℝ) * S.attn β u₀ (encode E) i k)
      - relu (1 - (N : ℝ) * S.attn β u₀ (encode E) i k)) = 1 := by
    apply clip_gadget_of_one
    have h2 := S.attn_close_quarter hβ (encode E) (encode_mem_Icc E) u₀ i k
    rwa [S.sum_unit_encode_of_single hu₀] at h2
  unfold hidMark
  rw [encode_of_not_mem hik]
  refine mark_gadget_of_ge ?_
  calc (3 / 4 : ℝ) ≤ 1 := by norm_num
    _ = clip (relu (2 - (N : ℝ) * S.attn β u₀ (encode E) i k)
          - relu (1 - (N : ℝ) * S.attn β u₀ (encode E) i k)) := h1.symm
    _ ≤ ∑ u, clip (relu (2 - (N : ℝ) * S.attn β u (encode E) i k)
          - relu (1 - (N : ℝ) * S.attn β u (encode E) i k)) :=
        Finset.single_le_sum
          (f := fun u => clip (relu (2 - (N : ℝ) * S.attn β u (encode E) i k)
            - relu (1 - (N : ℝ) * S.attn β u (encode E) i k)))
          (fun u _ => clip_nonneg _) (Finset.mem_univ u₀)

/-- The mark of attention 2 is `0` at a digit that does not have the cell as its only cell
left in any unit. -/
@[blueprint "lem:hid-mark-encode-of-not-single"
  (statement := /-- Let $\beta\ge\log(4|\kappa||C|)$ and let $g$ be the mark of attention 2
  on the encoding of a state $E$. If in none of its units the cell $i$ is the only cell
  that has the candidate $k$ in $E$, then $g_i[k]=0$. -/)]
theorem hidMark_encode_of_not_single
    (hβ : Real.log (4 * (Fintype.card κ : ℝ) * (Fintype.card C : ℝ)) ≤ β)
    {E : Set (C × Fin N)} {i : C} {k : Fin N}
    (h : ¬ ∃ u, {c' | S.unit u c' = S.unit u i ∧ k ∈ cands E c'} = {i}) :
    S.hidMark β (encode E) i k = 0 := by
  unfold hidMark
  by_cases hik : (i, k) ∈ E
  · rw [encode_of_mem hik]
    exact mark_gadget_of_zero _
  · have h0 : ∀ u, clip (relu (2 - (N : ℝ) * S.attn β u (encode E) i k)
        - relu (1 - (N : ℝ) * S.attn β u (encode E) i k)) = 0 := by
      intro u
      apply clip_gadget_of_two_le
      have h1 := abs_le.mp (S.attn_close_quarter hβ (encode E) (encode_mem_Icc E) u i k)
      have h2 := S.two_le_sum_unit_encode hik fun hu => h ⟨u, hu⟩
      linarith
    rw [encode_of_not_mem hik]
    refine mark_gadget_of_le ?_
    rw [Finset.sum_eq_zero fun u _ => h0 u]
    norm_num

/-- Attention 2 with its MLPs executes the hidden single rule on every binary state
(soundness is not needed). -/
@[blueprint "lem:hid-layer"
  (statement := /-- If $\beta\ge\log(4|\kappa||C|)$ (for Sudoku, $\log(12N^2)$), attention 2
  with its MLPs executes $\mathsf H$ exactly on the encoding of every state, sound or
  not. -/)]
theorem hidLayer_encode
    (hβ : Real.log (4 * (Fintype.card κ : ℝ) * (Fintype.card C : ℝ)) ≤ β)
    (E : Set (C × Fin N)) :
    S.hidLayer β (encode E) = encode (S.hid E) := by
  funext i k
  /-- Step 1: the unit sums $n_i^u[d]$ are within $\frac14$ of the number of cells of
  the unit that can take $d$, so the mark is binary: $g_i[d]=1$ if $i$ is the only cell
  of one of its units that can take $d$, and $g_i[d]=0$ otherwise. -/
  have hg1 : ∀ d, (∃ u, {c' | S.unit u c' = S.unit u i ∧ d ∈ cands E c'} = {i}) →
      S.hidMark β (encode E) i d = 1 := fun d h => S.hidMark_encode_of_single hβ h
  have hg0 : ∀ d, (¬ ∃ u, {c' | S.unit u c' = S.unit u i ∧ d ∈ cands E c'} = {i}) →
      S.hidMark β (encode E) i d = 0 := fun d h => S.hidMark_encode_of_not_single hβ h
  have hg : ∀ d, 0 ≤ S.hidMark β (encode E) i d := by
    intro d
    by_cases h : ∃ u, {c' | S.unit u c' = S.unit u i ∧ d ∈ cands E c'} = {i}
    · rw [hg1 d h]
      norm_num
    · rw [hg0 d h]
  /-- Step 2: if $(i,k)\in\mathsf H(E)$ the new entry is $0$: either $c_i[k]=0$ already,
  or some $d\ne k$ is marked, so that $c_i[k]-\mathbf 1^\top g_i+g_i[k]\le c_i[k]-1\le0$. -/
  have hin : (i, k) ∈ S.hid E → S.hidLayer β (encode E) i k = 0 := by
    intro hmem
    unfold hidLayer
    have hle : encode E i k - ∑ k', S.hidMark β (encode E) i k'
        + S.hidMark β (encode E) i k ≤ 0 := by
      rcases hmem with hmem | ⟨u, d, hdk, hu⟩
      · have h1 := Finset.single_le_sum (f := fun k' => S.hidMark β (encode E) i k')
          (fun k' _ => hg k') (Finset.mem_univ k)
        rw [encode_of_mem hmem]
        linarith
      · have h2 : S.hidMark β (encode E) i d + S.hidMark β (encode E) i k
            ≤ ∑ k', S.hidMark β (encode E) i k' := by
          rw [← Finset.sum_pair hdk]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun k' _ _ => hg k')
        rw [hg1 d ⟨u, hu⟩] at h2
        linarith [(encode_mem_Icc E i k).2]
    rw [relu_of_nonpos hle]
    exact clip_of_le (by norm_num)
  /-- Step 3: if $(i,k)\notin\mathsf H(E)$ then $c_i[k]=1$ and no $d\ne k$ is marked, so
  that $c_i[k]-\mathbf 1^\top g_i+g_i[k]=1$ and the entry is kept. -/
  have hout : (i, k) ∉ S.hid E → S.hidLayer β (encode E) i k = 1 := by
    intro hmem
    unfold hidLayer
    have hik : (i, k) ∉ E := fun h => hmem (Or.inl h)
    have hsum : ∑ k', S.hidMark β (encode E) i k' = S.hidMark β (encode E) i k :=
      Finset.sum_eq_single_of_mem k (Finset.mem_univ k) fun d _ hdk =>
        hg0 d fun ⟨u, hu⟩ => hmem (Or.inr ⟨u, d, hdk, hu⟩)
    rw [hsum, encode_of_not_mem hik, sub_add_cancel, relu_of_nonneg zero_le_one]
    exact clip_of_ge (by norm_num)
  by_cases hmem : (i, k) ∈ S.hid E
  · rw [hin hmem, encode_of_mem hmem]
  · rw [hout hmem, encode_of_not_mem hmem]

/-! ## One loop and its iterates -/

/-- One loop of the block is `Φ = 𝖧 ∘ 𝖤` on the binary states in which every cell has a
candidate (in particular on the sound states). -/
@[blueprint "lem:block-encode"
  (statement := /-- If $\beta\ge\log(4|\kappa||C|)$ (for Sudoku, $\log(12N^2)$), one loop of
  the block maps the encoding of a state $E$ in which every cell keeps a candidate (in
  particular, of a sound state) to the encoding of $\Phi(E)$. -/)]
theorem block_encode
    (hβ : Real.log (4 * (Fintype.card κ : ℝ) * (Fintype.card C : ℝ)) ≤ β)
    {E : Set (C × Fin N)} (hE : ∀ c, (cands E c).Nonempty) :
    S.block β (encode E) = encode (S.Phi E) := by
  /-- Step 1: every cell of $E$ has a candidate, so attention 1 maps the encoding of $E$
  to the encoding of $\mathsf E(E)$ (Lemma~\ref{lem:elim-layer}). -/
  have h1 : S.elimLayer β (encode E) = encode (S.elim E) := S.elimLayer_encode hβ hE
  /-- Step 2: attention 2 maps the encoding of $\mathsf E(E)$ to the encoding of
  $\mathsf H(\mathsf E(E))=\Phi(E)$ (Lemma~\ref{lem:hid-layer}, which needs no assumption
  on the state). -/
  have h2 : S.hidLayer β (encode (S.elim E)) = encode (S.hid (S.elim E)) :=
    S.hidLayer_encode hβ (S.elim E)
  unfold block
  rw [h1, h2]
  rfl

/-- The iterates of the block from the encoding of an arbitrary state `E`: `F^t` computes
`Φ^t(E)` as long as no cell has lost all its candidates. -/
@[blueprint "lem:block-iterate-encode"
  (statement := /-- Let $\beta\ge\log(4|\kappa||C|)$, let $E$ be a state and $t\ge0$. If
  every cell has a candidate in $\Phi^s(E)$ for every $s<t$, then $F^t$ maps the encoding
  of $E$ to the encoding of $\Phi^t(E)$. -/)]
theorem block_iterate_encode
    (hβ : Real.log (4 * (Fintype.card κ : ℝ) * (Fintype.card C : ℝ)) ≤ β)
    (E : Set (C × Fin N)) (t : ℕ)
    (hne : ∀ s < t, ∀ c, (cands (S.Phi^[s] E) c).Nonempty) :
    (S.block β)^[t] (encode E) = encode (S.Phi^[t] E) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    /-- Step 1: by the induction hypothesis the state after $t$ loops is the encoding of
    $\Phi^t(E)$, in which every cell has a candidate. -/
    have hprev : (S.block β)^[t] (encode E) = encode (S.Phi^[t] E) :=
      ih fun s hs => hne s (hs.trans (Nat.lt_succ_self t))
    /-- Step 2: one more loop applies $\Phi$ to it (Lemma~\ref{lem:block-encode}). -/
    have hstep : S.block β (encode (S.Phi^[t] E)) = encode (S.Phi (S.Phi^[t] E)) :=
      S.block_encode hβ (hne t (Nat.lt_succ_self t))
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hprev, hstep]

/-- **Theorem `thm:block` (construction), general form.** For every puzzle, solvable or
not, the state of `F^t` is the binary encoding of `Φ^t(G)` as long as no cell has lost all
its candidates. -/
@[blueprint "thm:block-nonempty"
  (statement := /-- Consider a unit system with $\kappa$ kinds, $N$ digits and finitely
  many cells $C$, and the block $F$ with attention scale $\beta\ge\log(4|\kappa||C|)$.
  For every puzzle $x$, solvable or not, and every $t\ge0$: if every cell has a candidate
  in $\Phi^s(G)$ for every $s<t$, then the state of $F^t$ is binary and equals (the
  encoding of) $\Phi^t(G)$. -/)]
theorem block_iterate_of_nonempty
    (hβ : Real.log (4 * (Fintype.card κ : ℝ) * (Fintype.card C : ℝ)) ≤ β)
    (x : C → Option (Fin N)) (t : ℕ)
    (hne : ∀ s < t, ∀ c, (cands (S.Phi^[s] (givens x)) c).Nonempty) :
    (S.block β)^[t] (encode (givens x)) = encode (S.Phi^[t] (givens x)) :=
  S.block_iterate_encode hβ (givens x) t hne

/-- **Theorem `thm:block` (construction).** For every solvable puzzle and every `t`, the
state of `F^t` is the binary encoding of `Φ^t(G)`. -/
@[blueprint "thm:block"
  (statement := /-- Consider a unit system with $\kappa$ kinds, $N$ digits and finitely
  many cells $C$ (for Sudoku on an $N\times N$ grid, $|\kappa|=3$ and $|C|=N^2$). The
  block $F$ (two softmax attention layers with $|\kappa|$ heads each, ReLU MLPs, one-hot
  positional codes of the unit indices, weights shared across positions and loops) with
  attention scale $\beta\ge\log(4|\kappa||C|)$ satisfies, for every solvable puzzle $x$
  and every $t\ge0$: the state of $F^t$ is binary and equals (the encoding of)
  $\Phi^t(G)$, where $G$ is the state that contains only the givens. -/)]
theorem block_iterate {a : C → Fin N} {x : C → Option (Fin N)} (ha : S.IsSolution x a)
    (hβ : Real.log (4 * (Fintype.card κ : ℝ) * (Fintype.card C : ℝ)) ≤ β) (t : ℕ) :
    (S.block β)^[t] (encode (givens x)) = encode (S.Phi^[t] (givens x)) := by
  /-- Step 1: the states $\Phi^s(G)$ are sound (part 1 of the theorem at the level of
  states), so every cell keeps its true digit as a candidate. -/
  have hne : ∀ s < t, ∀ c, (cands (S.Phi^[s] (givens x)) c).Nonempty := fun s _ c =>
    ⟨a c, mem_cands_of_subset_trueFacts (S.phi_iterate_sound ha s).1 c⟩
  /-- Step 2: apply the general form (Theorem~\ref{thm:block-nonempty}). -/
  exact S.block_iterate_of_nonempty hβ x t hne

end UnitSystem

/-! ## Sudoku -/

namespace Grid

variable {N : ℕ} (G : Grid N) {a : Cell N → Digit N} {x : Puzzle N} {β : ℝ}

/-- There are three kinds of units. -/
@[blueprint "lem:card-unit-kind"
  (statement := /-- There are exactly three kinds of units: rows, columns and boxes. -/)]
theorem card_unitKind : Fintype.card UnitKind = 3 := rfl

/-- For Sudoku the threshold `4 |κ| |C|` is `12 N²`. -/
@[blueprint "lem:four-mul-card-unit-kind-mul-card-cell"
  (statement := /-- For the $N\times N$ Sudoku grid, with $|\kappa|=3$ kinds of units and
  $|C|=N^2$ cells, $4|\kappa||C|=12N^2$. -/)]
theorem four_mul_card_unitKind_mul_card_cell (N : ℕ) :
    4 * (Fintype.card UnitKind : ℝ) * (Fintype.card (Cell N) : ℝ) = 12 * (N : ℝ) ^ 2 := by
  rw [card_unitKind, Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

/-- The scale condition `β ≥ log (24 N²)` of the paper implies the scale condition
`β ≥ log (4 |κ| |C|)` of the general theorems, for the unit system of a Sudoku grid. -/
@[blueprint "lem:log-card-le-of-log-le"
  (statement := /-- For the $N\times N$ Sudoku grid ($|\kappa|=3$, $|C|=N^2$), the
  condition $\beta\ge\log(24N^2)$ implies $\beta\ge\log(4|\kappa||C|)=\log(12N^2)$. -/)]
theorem log_card_le_of_log_le (hβ : Real.log (24 * (N : ℝ) ^ 2) ≤ β) :
    Real.log (4 * (Fintype.card UnitKind : ℝ) * (Fintype.card (Cell N) : ℝ)) ≤ β := by
  rw [four_mul_card_unitKind_mul_card_cell]
  refine le_trans ?_ hβ
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN' : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
    exact Real.log_le_log (by linarith) (by linarith)

/-- **Theorem `thm:block` for Sudoku, sharp scale.** With `β ≥ log (12 N²)`, for every
solvable puzzle and every `t`, the state of `F^t` is the binary encoding of `Φ^t(G)`. -/
@[blueprint "thm:block-sudoku-sharp"
  (statement := /-- Consider Sudoku on an $N\times N$ grid. The block $F$ with attention
  scale $\beta\ge\log(12N^2)$ satisfies, for every solvable puzzle $x$ and every $t\ge0$:
  the state of $F^t$ is binary and equals (the encoding of) $\Phi^t(G)$. -/)]
theorem block_iterate_sharp (ha : G.units.IsSolution x a)
    (hβ : Real.log (12 * (N : ℝ) ^ 2) ≤ β) (t : ℕ) :
    (G.units.block β)^[t] (encode (givens x)) = encode (G.units.Phi^[t] (givens x)) :=
  G.units.block_iterate ha (by rwa [four_mul_card_unitKind_mul_card_cell]) t

/-- **Theorem `thm:block` for Sudoku, as stated in the paper.** With `β ≥ log (24 N²)`,
for every solvable puzzle and every `t`, the state of `F^t` is the binary encoding of
`Φ^t(G)`. -/
@[blueprint "thm:block-sudoku"
  (statement := /-- Consider Sudoku on an $N\times N$ grid. The block $F$ (two softmax
  attention layers with three heads each, ReLU MLPs, one-hot positional codes of the row,
  column and box indices, weights shared across positions and loops) with attention scale
  $\beta\ge\log(24N^2)$ satisfies, for every solvable puzzle $x$ and every $t\ge0$: the
  state of $F^t$ is binary and equals (the encoding of) $\Phi^t(G)$, where $G$ is the
  state that contains only the givens. -/)]
theorem block_iterate (ha : G.units.IsSolution x a)
    (hβ : Real.log (24 * (N : ℝ) ^ 2) ≤ β) (t : ℕ) :
    (G.units.block β)^[t] (encode (givens x)) = encode (G.units.Phi^[t] (givens x)) :=
  G.units.block_iterate ha (log_card_le_of_log_le hβ) t

end Grid

/-! ## Latin squares -/

/-- **Theorem `thm:block` for Latin squares.** The block of the unit system of the Latin
squares of side `N` has two heads (rows and columns); with `β ≥ log (8 N²)` it executes
singles propagation exactly on every solvable puzzle. -/
@[blueprint "thm:block-latin"
  (statement := /-- Consider Latin squares of side $N$ (two kinds of units: rows and
  columns). The block $F$ with two heads per attention layer and attention scale
  $\beta\ge\log(8N^2)$ satisfies, for every solvable puzzle $x$ and every $t\ge0$: the
  state of $F^t$ is binary and equals (the encoding of) $\Phi^t(G)$. -/)]
theorem UnitSystem.latinSquare_block_iterate {N : ℕ} {a : Cell N → Fin N}
    {x : Cell N → Option (Fin N)} {β : ℝ} (ha : (latinSquare N).IsSolution x a)
    (hβ : Real.log (8 * (N : ℝ) ^ 2) ≤ β) (t : ℕ) :
    ((latinSquare N).block β)^[t] (encode (givens x))
      = encode ((latinSquare N).Phi^[t] (givens x)) := by
  refine (latinSquare N).block_iterate ha ?_ t
  have h : 4 * (Fintype.card Bool : ℝ) * (Fintype.card (Cell N) : ℝ) = 8 * (N : ℝ) ^ 2 := by
    rw [Fintype.card_bool, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  rwa [h]

end LoopTransformer
