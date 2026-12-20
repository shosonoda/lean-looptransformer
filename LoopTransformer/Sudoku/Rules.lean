import LoopTransformer.Sudoku.Defs
import LoopTransformer.Rules.Order

/-!
# Singles propagation (Theorem `thm:block`, parts 1 to 3 at the level of states)

Everything is stated for a unit system `S : UnitSystem C κ B N` (Sudoku is the instance
`Grid.units` with three kinds of units). The rules `𝖤` and `𝖧` are rules for the solution
of a solvable puzzle; the loop `Φ = 𝖧 ∘ 𝖤` of the block and the round `Ψ = 𝖤 ∘ 𝖧` of the
reference propagation are interleaved; the fixed point is the closure under singles; the
loop counts agree with the rounds of the reference.

Parts 1 and 2 need no finiteness (the cells may be infinite, the units are finite); the
statements about fixed points and loop counts assume that there are finitely many cells.
-/

namespace LoopTransformer

namespace UnitSystem

section Cands

variable {C D : Type*} {a : C → D}

/-! ## Candidates in sound states -/

/-- In a sound state the true digit of a cell is a candidate. -/
@[blueprint "lem:mem-cands-of-subset-true-facts"
  (statement := /-- For an assignment $a$ and a sound state $E\subseteq\mathcal T_a$, the
  digit $a(c)$ is a candidate of the cell $c$ in $E$, for every cell $c$. -/)]
theorem mem_cands_of_subset_trueFacts {E : Set (C × D)} (hE : E ⊆ trueFacts a) (c : C) :
    a c ∈ cands E c := fun h => hE h rfl

/-- In a sound state the single candidate of a cell is its true digit. -/
@[blueprint "lem:eq-of-cands-eq-singleton"
  (statement := /-- If $E\subseteq\mathcal T_a$ is a sound state and the cell $c$ has the
  single candidate $d$ in $E$, then $a(c)=d$. -/)]
theorem eq_of_cands_eq_singleton {E : Set (C × D)} (hE : E ⊆ trueFacts a) {c : C}
    {d : D} (h : cands E c = {d}) : a c = d := by
  have := mem_cands_of_subset_trueFacts hE c
  rwa [h] at this

/-- A single candidate of a state persists in every larger sound state. -/
@[blueprint "lem:cands-eq-singleton-of-subset"
  (statement := /-- Let $E\subseteq E'\subseteq\mathcal T_a$. If the cell $c$ has the single
  candidate $d$ in $E$, then $c$ has the single candidate $d$ in $E'$. -/)]
theorem cands_eq_singleton_of_subset {E E' : Set (C × D)} (hEE' : E ⊆ E')
    (hE' : E' ⊆ trueFacts a) {c : C} {d : D} (h : cands E c = {d}) :
    cands E' c = {d} := by
  have hsub : cands E' c ⊆ {d} := by
    rw [← h]
    exact fun d' hd' hmem => hd' (hEE' hmem)
  exact (Set.subset_singleton_iff_eq.mp hsub).resolve_left
    (Set.nonempty_of_mem (mem_cands_of_subset_trueFacts hE' c)).ne_empty

/-- A cell with one candidate keeps one candidate in every larger sound state. -/
@[blueprint "lem:is-single-of-subset"
  (statement := /-- Let $E\subseteq E'\subseteq\mathcal T_a$. A cell that is single in $E$
  is single in $E'$. -/)]
theorem isSingle_of_subset {E E' : Set (C × D)} (hEE' : E ⊆ E') (hE' : E' ⊆ trueFacts a)
    {c : C} (h : IsSingle E c) : IsSingle E' c :=
  h.imp fun _ hd => cands_eq_singleton_of_subset hEE' hE' hd

end Cands

variable {C κ B : Type*} {N : ℕ} (S : UnitSystem C κ B N) {a : C → Fin N}
  {x : C → Option (Fin N)}

/-- In a valid grid every digit occurs in every unit. -/
@[blueprint "lem:exists-unit-eq-of-is-valid"
  (statement := /-- Let $a$ be a valid filled grid of a unit system (peers carry different
  digits). For every kind $u$, every cell $c$ and every digit $d$, the unit of kind $u$
  that contains $c$ has a cell $c'$ with $a(c')=d$. -/)]
theorem exists_unit_eq_of_isValid (ha : S.IsValid a) (u : κ) (c : C)
    (d : Fin N) : ∃ c', S.unit u c' = S.unit u c ∧ a c' = d := by
  /-- Step 1: $a$ is injective on the unit, because two distinct cells of a unit are
  peers. -/
  have hinj : Function.Injective fun c' : {c' : C // S.unit u c' = S.unit u c} => a c'.1 := by
    intro c₁ c₂ h
    by_contra hne
    exact ha c₁.1 c₂.1 ⟨fun h' => hne (Subtype.ext h'), u, c₁.2.trans c₂.2.symm⟩ h
  /-- Step 2: the unit has $N$ cells and there are $N$ digits, so $a$ maps the unit onto
  the digits. -/
  have hbij := hinj.bijective_of_nat_card_le (by rw [S.unit_card]; simp)
  obtain ⟨c', hc'⟩ := hbij.2 d
  exact ⟨c'.1, c'.2, hc'⟩

/-- In a sound state, the last cell of a unit that can hold the digit `d` holds `d`. -/
@[blueprint "lem:eq-of-hidden-single"
  (statement := /-- Let $a$ be a valid filled grid of a unit system and
  $E\subseteq\mathcal T_a$ a sound state. If $c$ is the only cell of its unit of kind $u$
  that has the candidate $d$ in $E$, then $a(c)=d$. -/)]
theorem eq_of_hidden_single (ha : S.IsValid a) {E : Set (C × Fin N)} (hE : E ⊆ trueFacts a)
    {u : κ} {c : C} {d : Fin N}
    (h : {c' | S.unit u c' = S.unit u c ∧ d ∈ cands E c'} = {c}) : a c = d := by
  obtain ⟨c', hu, hac'⟩ := S.exists_unit_eq_of_isValid ha u c d
  have hmem : c' ∈ {c' | S.unit u c' = S.unit u c ∧ d ∈ cands E c'} :=
    ⟨hu, hac' ▸ mem_cands_of_subset_trueFacts hE c'⟩
  rw [h] at hmem
  rw [← hac', hmem]

/-! ## The rules -/

/-- Elimination is inflationary, monotone and sound on the sound states. -/
@[blueprint "lem:elim-rule"
  (statement := /-- For every unit system with $\kappa$ kinds, on the sound states of a
  solvable puzzle, elimination $\mathsf E$ is inflationary, monotone and sound. -/)]
theorem elim_isRule (ha : S.IsValid a) : IsRule (trueFacts a) S.elim := by
  refine ⟨fun E _ => Set.subset_union_left, ?_, ?_⟩
  · /-- Step 1 (monotone): for sound $E\subseteq E'$ a cell with the single candidate $d$
    in $E$ has the single candidate $d$ in $E'$, because its true digit stays a candidate. -/
    rintro E E' hEE' hE' p (hp | ⟨c', hpeer, hc'⟩)
    · exact Or.inl (hEE' hp)
    · exact Or.inr ⟨c', hpeer, cands_eq_singleton_of_subset hEE' hE' hc'⟩
  · /-- Step 2 (sound): if $c'$ has the single candidate $d$ in a sound state then
    $a(c')=d$, so a peer of $c'$ does not hold $d$. -/
    rintro E hE p (hp | ⟨c', hpeer, hc'⟩)
    · exact hE hp
    · intro h
      exact ha c' p.1 hpeer ((eq_of_cands_eq_singleton hE hc').trans h.symm)

/-- The hidden single rule is inflationary, monotone and sound on the sound states. -/
@[blueprint "lem:hid-rule"
  (statement := /-- For every unit system with $\kappa$ kinds, on the sound states of a
  solvable puzzle, the hidden single rule $\mathsf H$ is inflationary, monotone and
  sound. -/)]
theorem hid_isRule (ha : S.IsValid a) : IsRule (trueFacts a) S.hid := by
  refine ⟨fun E _ => Set.subset_union_left, ?_, ?_⟩
  · /-- Step 1 (monotone): if $c$ is the last cell of its unit with candidate $d$ in a
    sound $E$, then $a(c)=d$; in a sound $E'\supseteq E$ the cell $c$ keeps the candidate
    $d$ and no other cell of the unit has it. -/
    rintro E E' hEE' hE' p (hp | ⟨u, d, hd, hset⟩)
    · exact Or.inl (hEE' hp)
    · refine Or.inr ⟨u, d, hd, ?_⟩
      have had : a p.1 = d := S.eq_of_hidden_single ha (hEE'.trans hE') hset
      have hsub : {c' | S.unit u c' = S.unit u p.1 ∧ d ∈ cands E' c'} ⊆ {p.1} := by
        rw [← hset]
        exact fun c' hc' => ⟨hc'.1, fun h => hc'.2 (hEE' h)⟩
      have hmem : p.1 ∈ {c' | S.unit u c' = S.unit u p.1 ∧ d ∈ cands E' c'} :=
        ⟨rfl, had ▸ mem_cands_of_subset_trueFacts hE' p.1⟩
      exact (Set.subset_singleton_iff_eq.mp hsub).resolve_left
        (Set.nonempty_of_mem hmem).ne_empty
  · /-- Step 2 (sound): the digit $d$ occurs in the unit, at a cell that still has the
    candidate $d$; this cell is $c$, so $a(c)=d$ and the other digits are excluded. -/
    rintro E hE p (hp | ⟨u, d, hd, hset⟩)
    · exact hE hp
    · exact fun h => hd ((S.eq_of_hidden_single ha hE hset).symm.trans h)

/-- The singles rules form a family of rules. -/
@[blueprint "lem:singles-rules-is-rule"
  (statement := /-- For a valid filled grid $a$, each member of the family
  $\{\mathsf E,\mathsf H\}$ of singles rules is a rule relative to $\mathcal T_a$:
  inflationary, monotone and sound on the sound states. -/)]
theorem singlesRules_isRule (ha : S.IsValid a) (k : Bool) :
    IsRule (trueFacts a) (S.singlesRules k) := by
  cases k
  · exact S.elim_isRule ha
  · exact S.hid_isRule ha

/-- The state of the givens is sound. -/
@[blueprint "lem:givens-subset-true-facts"
  (statement := /-- If $a$ is a solution of the puzzle $x$, the state $G=G(x)$ of the
  givens is sound: $G\subseteq\mathcal T_a$. -/)]
theorem givens_subset_trueFacts (ha : S.IsSolution x a) : givens x ⊆ trueFacts a := by
  rintro p ⟨d, hx, hd⟩ h
  exact hd (h.symm.trans (ha.2 p.1 d hx))

/-- `Φ` is inflationary, monotone and sound on the sound states. -/
@[blueprint "lem:phi-is-rule"
  (statement := /-- For a valid filled grid $a$, the map $\Phi=\mathsf H\circ\mathsf E$ is
  inflationary, monotone and sound on the sound states $E\subseteq\mathcal T_a$. -/)]
theorem phi_isRule (ha : S.IsValid a) : IsRule (trueFacts a) S.Phi := by
  have hE := S.elim_isRule ha
  have hH := S.hid_isRule ha
  exact ⟨fun E h => (hE.inflationary h).trans (hH.inflationary (hE.sound h)),
    fun E E' hEE' hE' => hH.monotone (hE.monotone hEE' hE') (hE.sound hE'),
    fun E h => hH.sound (hE.sound h)⟩

/-! ## Part 1: the states of the loop are sound and increase -/

/-- **Theorem `thm:block`, part 1 (states).** The states `Φ^t(G)` are sound and their
candidates only decrease. -/
@[blueprint "thm:block-1"
  (statement := /-- For every unit system with $\kappa$ kinds (the cells may be infinite),
  every solvable puzzle and every $t\ge0$, the state $\Phi^t(G)$ is sound and its
  candidates only decrease:
  $\Phi^t(G)\subseteq\Phi^{t+1}(G)\subseteq\mathcal T_a$. -/)]
theorem phi_iterate_sound (ha : S.IsSolution x a) (t : ℕ) :
    S.Phi^[t] (givens x) ⊆ trueFacts a ∧ S.Phi^[t] (givens x) ⊆ S.Phi^[t + 1] (givens x) := by
  have hΦ := S.phi_isRule ha.1
  /-- Step 1: soundness, by induction on $t$ ($G$ is sound and $\Phi$ is sound). -/
  have hsound : ∀ t, S.Phi^[t] (givens x) ⊆ trueFacts a := by
    intro t
    induction t with
    | zero => exact S.givens_subset_trueFacts ha
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact hΦ.sound ih
  /-- Step 2: $\Phi$ is inflationary on the sound state $\Phi^t(G)$. -/
  refine ⟨hsound t, ?_⟩
  rw [Function.iterate_succ_apply']
  exact hΦ.inflationary (hsound t)

/-- The states of the loop increase. -/
@[blueprint "lem:phi-iterate-mono"
  (statement := /-- For a solvable puzzle, the states of the loop increase:
  $\Phi^s(G)\subseteq\Phi^t(G)$ for all $s\le t$. -/)]
theorem phi_iterate_mono (ha : S.IsSolution x a) : Monotone fun t => S.Phi^[t] (givens x) :=
  monotone_nat_of_le_succ fun t => (S.phi_iterate_sound ha t).2

/-! ## Part 2: the loop and the reference round are interleaved -/

/-- The identity `Ψ^t ∘ 𝖤 = 𝖤 ∘ Φ^t`, for every state. -/
@[blueprint "lem:psi-iterate-elim"
  (statement := /-- For every state $E$ and every $t\ge0$,
  $\Psi^t(\mathsf E(E))=\mathsf E(\Phi^t(E))$. -/)]
theorem psi_iterate_elim (E : Set (C × Fin N)) (t : ℕ) :
    S.Psi^[t] (S.elim E) = S.elim (S.Phi^[t] E) := by
  have h : Function.Semiconj S.elim S.Phi S.Psi := fun _ => rfl
  exact ((h.iterate_right t).eq E).symm

/-- **Theorem `thm:block`, part 2.** `Φ^t(G) ⊆ Ψ^t(𝖤(G)) = 𝖤(Φ^t(G)) ⊆ Φ^{t+1}(G)`. -/
@[blueprint "thm:block-2"
  (statement := /-- With $\Phi=\mathsf H\circ\mathsf E$ and $\Psi=\mathsf E\circ\mathsf H$,
  for every solvable puzzle of a unit system with $\kappa$ kinds,
  $\Phi^t(G)\subseteq\Psi^t(\mathsf E(G))=\mathsf E(\Phi^t(G))\subseteq\Phi^{t+1}(G)$. -/)]
theorem phi_sandwich (ha : S.IsSolution x a) (t : ℕ) :
    S.Phi^[t] (givens x) ⊆ S.Psi^[t] (S.elim (givens x)) ∧
      S.Psi^[t] (S.elim (givens x)) = S.elim (S.Phi^[t] (givens x)) ∧
      S.elim (S.Phi^[t] (givens x)) ⊆ S.Phi^[t + 1] (givens x) := by
  have hE := S.elim_isRule ha.1
  have hH := S.hid_isRule ha.1
  have hsound := (S.phi_iterate_sound ha t).1
  /-- Step 1: the identity $\Psi^t\circ\mathsf E=\mathsf E\circ\Phi^t$. -/
  have heq := S.psi_iterate_elim (givens x) t
  /-- Step 2: the two inclusions, since $\mathsf E$ and $\mathsf H$ are inflationary. -/
  refine ⟨?_, heq, ?_⟩
  · rw [heq]
    exact hE.inflationary hsound
  · rw [Function.iterate_succ_apply']
    exact hH.inflationary (hE.sound hsound)

/-! ## Part 3: fixed point, confirmed cells, loop counts -/

/-- The loop and the synchronous update `Γ = 𝖤 ∪ 𝖧` of Section 2 are interleaved:
`Γ^t ⊆ Φ^t ⊆ Γ^{2t}`. -/
@[blueprint "lem:phi-sync"
  (statement := /-- For the synchronous update $\Gamma=\mathsf E\cup\mathsf H$ of the
  family $\{\mathsf E,\mathsf H\}$, $\Gamma^t(G)\subseteq\Phi^t(G)\subseteq\Gamma^{2t}(G)$. -/)]
theorem syncIter_subset_phi_iterate (ha : S.IsSolution x a) (t : ℕ) :
    syncIter S.singlesRules (givens x) t ⊆ S.Phi^[t] (givens x) ∧
      S.Phi^[t] (givens x) ⊆ syncIter S.singlesRules (givens x) (2 * t) := by
  have hE := S.elim_isRule ha.1
  have hH := S.hid_isRule ha.1
  have hΦ := fun t => (S.phi_iterate_sound ha t).1
  have hΓ := syncIter_subset_true (S.singlesRules_isRule ha.1) (S.givens_subset_trueFacts ha)
  constructor
  · /-- Step 1: $\Gamma^t\subseteq\Phi^t$ by induction, since
    $\mathsf E(\Gamma^t)\cup\mathsf H(\Gamma^t)\subseteq\mathsf H(\mathsf E(\Phi^t))$. -/
    induction t with
    | zero => exact subset_rfl
    | succ t ih =>
      rw [syncIter_succ, Function.iterate_succ_apply']
      intro p hp
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hp
      cases k with
      | false => exact hH.inflationary (hE.sound (hΦ t)) (hE.monotone ih (hΦ t) hk)
      | true =>
        exact hH.monotone (ih.trans (hE.inflationary (hΦ t))) (hE.sound (hΦ t)) hk
  · /-- Step 2: $\Phi^t\subseteq\Gamma^{2t}$ by induction, since
    $\mathsf H(\mathsf E(\Gamma^{2t}))\subseteq\mathsf H(\Gamma^{2t+1})\subseteq
    \Gamma^{2t+2}$. -/
    induction t with
    | zero => exact subset_rfl
    | succ t ih =>
      have h1 : S.elim (S.Phi^[t] (givens x)) ⊆
          syncIter S.singlesRules (givens x) (2 * t + 1) := by
        rw [syncIter_succ]
        exact (hE.monotone ih (hΓ _)).trans
          (Set.subset_iUnion (fun k => S.singlesRules k _) false)
      rw [Function.iterate_succ_apply', show 2 * (t + 1) = 2 * t + 1 + 1 by ring,
        syncIter_succ]
      exact (hH.monotone h1 (hΓ _)).trans
        (Set.subset_iUnion (fun k => S.singlesRules k _) true)

/-- **Theorem `thm:block`, part 3 (fixed point).** The iteration of `Φ` reaches a fixed
point, and every fixed point `Φ^{t+1}(G) = Φ^t(G)` is the closure under singles. -/
@[blueprint "thm:block-3a"
  (statement := /-- For a solvable puzzle of a unit system with finitely many cells, the
  iteration of $\Phi$ from $G$ reaches a fixed point, and the fixed point is the closure
  of $G$ under singles (under $\{\mathsf E,\mathsf H\}$). -/)]
theorem phi_fixed_point [Finite C] (ha : S.IsSolution x a) :
    (∃ t, S.Phi^[t + 1] (givens x) = S.Phi^[t] (givens x)) ∧
      ∀ t, S.Phi^[t + 1] (givens x) = S.Phi^[t] (givens x) →
        S.Phi^[t] (givens x) = ruleClosure S.singlesRules (givens x) := by
  have hE := S.elim_isRule ha.1
  have hH := S.hid_isRule ha.1
  constructor
  · /-- Step 1: the states $\Phi^t(G)$ increase in a finite lattice, so they stabilize. -/
    obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition ⟨_, S.phi_iterate_mono ha⟩
    exact ⟨n, (hn (n + 1) (Nat.le_succ n)).symm⟩
  · intro t ht
    have hsound := (S.phi_iterate_sound ha t).1
    rw [Function.iterate_succ_apply'] at ht
    apply Set.Subset.antisymm
    · /-- Step 2: $\Phi^t(G)\subseteq\Gamma^{2t}(G)\subseteq\Gamma^\infty$. -/
      exact (S.syncIter_subset_phi_iterate ha t).2.trans (syncIter_subset_ruleClosure _ _ _)
    · /-- Step 3: a fixed point $F$ of $\Phi$ is closed under $\mathsf E$ and $\mathsf H$,
      because $F\subseteq\mathsf E(F)\subseteq\mathsf H(\mathsf E(F))=F$; it is sound and
      contains $G$, so it contains the closure. -/
      have hEF : S.elim (S.Phi^[t] (givens x)) ⊆ S.Phi^[t] (givens x) :=
        (hH.inflationary (hE.sound hsound)).trans ht.subset
      refine ruleClosure_subset_of_closed (S.singlesRules_isRule ha.1)
        (S.phi_iterate_mono ha (Nat.zero_le t)) hsound fun k => ?_
      cases k with
      | false => exact hEF
      | true =>
        exact (hH.monotone (hE.inflationary hsound) (hE.sound hsound)).trans ht.subset

/-- **Theorem `thm:block`, part 3 (confirmed cells).** The cells confirmed by the reference
up to round `r` are exactly the cells with one candidate in `Φ^r(G)`. -/
@[blueprint "thm:block-3b"
  (statement := /-- The cells confirmed by the reference up to round $r$ are exactly the
  cells with one candidate in $\Phi^r(G)$. -/)]
theorem confirmed_eq (x : C → Option (Fin N)) (r : ℕ) :
    S.confirmed x r = {c | IsSingle (S.Phi^[r] (givens x)) c} := by
  cases r with
  | zero => rfl
  | succ r =>
    /-- Step 1: by the identity of part 2,
    $\mathsf H(C_r)=\mathsf H(\mathsf E(\Phi^r(G)))=\Phi^{r+1}(G)$. -/
    have h : S.hid (S.refState x r) = S.Phi^[r + 1] (givens x) := by
      rw [refState, S.psi_iterate_elim, Function.iterate_succ_apply']
      rfl
    rw [← h]
    rfl

/-- The confirmed sets increase with the round. -/
@[blueprint "lem:confirmed-mono"
  (statement := /-- For a solvable puzzle $x$, the set of the cells confirmed by the
  reference up to round $r$ increases with $r$. -/)]
theorem confirmed_mono (ha : S.IsSolution x a) : Monotone (S.confirmed x) := by
  intro r s hrs c hc
  rw [S.confirmed_eq] at hc ⊢
  exact isSingle_of_subset (S.phi_iterate_mono ha hrs) (S.phi_iterate_sound ha s).1 hc

/-- The rounds in which the reference confirms a cell are bounded. -/
@[blueprint "lem:bdd-above-confirmed-ne"
  (statement := /-- For a solvable puzzle $x$ of a unit system with finitely many cells,
  the set of the rounds $r\ge1$ in which the reference confirms a cell (the cells
  confirmed up to round $r$ differ from those confirmed up to round $r-1$) is bounded. -/)]
theorem bddAbove_confirmed_ne [Finite C] (ha : S.IsSolution x a) :
    BddAbove {r | S.confirmed x r ≠ S.confirmed x (r - 1)} := by
  obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition ⟨_, S.confirmed_mono ha⟩
  refine ⟨n, fun r hr => ?_⟩
  by_contra hlt
  exact hr ((hn r (by omega)).symm.trans (hn (r - 1) (by omega)))

/-- No cell is confirmed after round `D_s(x)`. -/
@[blueprint "lem:confirmed-eq-of-singles-depth-le"
  (statement := /-- For a solvable puzzle $x$ of a unit system with finitely many cells
  and every $r\ge D_{\mathrm s}(x)$, the cells confirmed by the reference up to round $r$
  are the cells confirmed up to round $D_{\mathrm s}(x)$. -/)]
theorem confirmed_eq_of_singlesDepth_le [Finite C] (ha : S.IsSolution x a) {r : ℕ}
    (hr : S.singlesDepth x ≤ r) : S.confirmed x r = S.confirmed x (S.singlesDepth x) := by
  induction r, hr using Nat.le_induction with
  | base => rfl
  | succ r hr ih =>
    have hnot : r + 1 ∉ {r | S.confirmed x r ≠ S.confirmed x (r - 1)} :=
      notMem_of_csSup_lt (Nat.lt_succ_of_le hr) (S.bddAbove_confirmed_ne ha)
    rw [← ih]
    exact not_not.mp hnot

/-- If `D_s(x) ≥ 1`, a cell is confirmed in round `D_s(x)`. (No assumption on the puzzle:
if the rounds that confirm a cell were unbounded, `D_s(x)` would be `0` by convention.) -/
@[blueprint "lem:confirmed-singles-depth-ne"
  (statement := /-- For a puzzle $x$ with $D_{\mathrm s}(x)\ge1$, the reference
  confirms a cell in round $D_{\mathrm s}(x)$: the cells confirmed up to round
  $D_{\mathrm s}(x)$ differ from those confirmed up to round $D_{\mathrm s}(x)-1$. -/)]
theorem confirmed_singlesDepth_ne (h : S.singlesDepth x ≠ 0) :
    S.confirmed x (S.singlesDepth x) ≠ S.confirmed x (S.singlesDepth x - 1) := by
  have hne : {r | S.confirmed x r ≠ S.confirmed x (r - 1)}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact h (by simp [singlesDepth, hempty])
  have hbdd : BddAbove {r | S.confirmed x r ≠ S.confirmed x (r - 1)} := by
    by_contra hb
    exact h (by simp [singlesDepth, csSup_of_not_bddAbove hb])
  exact Nat.sSup_mem hne hbdd

/-- Once the loop is stationary it stays stationary. -/
@[blueprint "lem:phi-iterate-eq-of-fixed"
  (statement := /-- For every state $E$, if $\Phi^{t+1}(E)=\Phi^t(E)$ then
  $\Phi^m(E)=\Phi^t(E)$ for every $m\ge t$. -/)]
theorem phi_iterate_eq_of_fixed {E : Set (C × Fin N)} {t : ℕ}
    (h : S.Phi^[t + 1] E = S.Phi^[t] E) {m : ℕ} (hm : t ≤ m) : S.Phi^[m] E = S.Phi^[t] E := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [Function.iterate_succ_apply'] at h
    rw [Function.iterate_succ_apply', ih, h]

/-- If a loop confirms no new cell of a sound state, the next loop changes nothing. -/
@[blueprint "lem:phi-phi-eq-of-is-single"
  (statement := /-- Let $a$ be a valid filled grid and $E\subseteq\mathcal T_a$ a sound
  state. If every cell that is single in $\Phi(E)$ is single in $E$, then
  $\Phi(\Phi(E))=\Phi(E)$. -/)]
theorem phi_phi_eq_of_isSingle (ha : S.IsValid a) {E : Set (C × Fin N)} (hE : E ⊆ trueFacts a)
    (h : ∀ c, IsSingle (S.Phi E) c → IsSingle E c) : S.Phi (S.Phi E) = S.Phi E := by
  have hEl := S.elim_isRule ha
  have hHi := S.hid_isRule ha
  have hE1 : S.elim E ⊆ trueFacts a := hEl.sound hE
  have hE2 : S.Phi E ⊆ trueFacts a := hHi.sound hE1
  have hsub : E ⊆ S.Phi E := (S.phi_isRule ha).inflationary hE
  -- `𝖧(𝖤(E)) = 𝖤(E)`: a hidden single of `𝖤(E)` is single in `Φ(E)`, hence already in `E`.
  have hA : S.hid (S.elim E) = S.elim E := by
    refine Set.Subset.antisymm ?_ Set.subset_union_left
    rintro p (hp | ⟨u, d, hd, hset⟩)
    · exact hp
    · have had : a p.1 = d := S.eq_of_hidden_single ha hE1 hset
      have hsing : cands (S.Phi E) p.1 = {d} := by
        apply Set.Subset.antisymm
        · intro d' hd'
          by_contra hne
          exact hd' (Or.inr ⟨u, d, fun h => hne h.symm, hset⟩)
        · rw [Set.singleton_subset_iff, ← had]
          exact mem_cands_of_subset_trueFacts hE2 _
      obtain ⟨d₀, hd₀⟩ := h p.1 ⟨d, hsing⟩
      have hdd : d₀ = d := Set.singleton_eq_singleton_iff.mp
        ((cands_eq_singleton_of_subset hsub hE2 hd₀).symm.trans hsing)
      have hnot : p.2 ∉ cands E p.1 := by
        rw [hd₀, hdd]
        exact fun h => hd h.symm
      exact Or.inl (not_not.mp hnot)
  -- `𝖤(Φ(E)) = Φ(E)`: a single cell of `Φ(E)` is single in `E`, so `𝖤(E)` used it already.
  have hB : S.elim (S.Phi E) = S.Phi E := by
    refine Set.Subset.antisymm ?_ Set.subset_union_left
    rintro p (hp | ⟨c', hpeer, hc'⟩)
    · exact hp
    · obtain ⟨d₀, hd₀⟩ := h c' ⟨p.2, hc'⟩
      have hdd : d₀ = p.2 := Set.singleton_eq_singleton_iff.mp
        ((cands_eq_singleton_of_subset hsub hE2 hd₀).symm.trans hc')
      exact hHi.inflationary hE1 (Or.inr ⟨c', hpeer, hdd ▸ hd₀⟩)
  change S.hid (S.elim (S.Phi E)) = S.Phi E
  rw [hB]
  change S.hid (S.hid (S.elim E)) = S.hid (S.elim E)
  rw [hA, hA]

/-- **Theorem `thm:block`, part 3 (puzzles closed by singles).** On a puzzle closed by
singles the first loop at which every cell has one candidate is `D_s(x)`. -/
@[blueprint "thm:block-3c"
  (statement := /-- On a puzzle closed by singles (unit system with finitely many cells),
  the first loop at which every cell has one candidate equals $D_{\mathrm s}(x)$. -/)]
theorem isLeast_decided_singlesDepth [Finite C] (ha : S.IsSolution x a)
    (hclosed : Decided (ruleClosure S.singlesRules (givens x))) :
    IsLeast {t | Decided (S.Phi^[t] (givens x))} (S.singlesDepth x) := by
  have hmono := S.confirmed_mono ha
  have hmem : ∀ t, Decided (S.Phi^[t] (givens x)) ↔ S.confirmed x t = Set.univ := by
    intro t
    rw [S.confirmed_eq, Set.eq_univ_iff_forall]
    rfl
  have hup : ∀ t r, t ≤ r → S.confirmed x t = Set.univ → S.confirmed x r = Set.univ :=
    fun t r htr ht => Set.univ_subset_iff.mp (ht ▸ hmono htr)
  /-- Step 1: the loop reaches a fixed point, which is the closure, so every cell is
  confirmed at some round $t_0$. -/
  obtain ⟨⟨t₀, ht₀⟩, hfix⟩ := S.phi_fixed_point ha
  have hdec : S.confirmed x t₀ = Set.univ := by
    rw [← hmem, hfix t₀ ht₀]
    exact hclosed
  constructor
  · /-- Step 2: no cell is confirmed after round $D_{\mathrm s}$, so every cell is
    confirmed at round $D_{\mathrm s}$. -/
    change Decided _
    rw [hmem, ← S.confirmed_eq_of_singlesDepth_le ha (le_max_right t₀ _)]
    exact hup _ _ (le_max_left t₀ _) hdec
  · /-- Step 3: if every cell were confirmed at a round $t<D_{\mathrm s}$, no cell would
    be confirmed in round $D_{\mathrm s}\ge1$, a contradiction. -/
    intro t ht
    by_contra hlt
    have ht' := (hmem t).mp ht
    refine S.confirmed_singlesDepth_ne (x := x) (by omega) ?_
    rw [hup t _ (by omega) ht', hup t _ (by omega) ht']

/-- **Theorem `thm:block`, part 3 (general puzzles).** The state stops changing after
`D_s(x)` or `D_s(x) + 1` loops. -/
@[blueprint "thm:block-3d"
  (statement := /-- In general (solvable puzzle, unit system with finitely many cells),
  the state stops changing after $D_{\mathrm s}(x)$ or $D_{\mathrm s}(x)+1$ loops. -/)]
theorem isLeast_stable_singlesDepth [Finite C] (ha : S.IsSolution x a) :
    IsLeast {t | S.Phi^[t + 1] (givens x) = S.Phi^[t] (givens x)} (S.singlesDepth x) ∨
      IsLeast {t | S.Phi^[t + 1] (givens x) = S.Phi^[t] (givens x)} (S.singlesDepth x + 1) := by
  /-- Step 1: the state changes at every loop before $D_{\mathrm s}$: if it were
  stationary from some $t<D_{\mathrm s}$ on, no cell would be confirmed in round
  $D_{\mathrm s}$. -/
  have hlow : ∀ t, S.Phi^[t + 1] (givens x) = S.Phi^[t] (givens x) → S.singlesDepth x ≤ t := by
    intro t ht
    by_contra hlt
    refine S.confirmed_singlesDepth_ne (x := x) (by omega) ?_
    rw [S.confirmed_eq, S.confirmed_eq, S.phi_iterate_eq_of_fixed ht (by omega : t ≤ _),
      S.phi_iterate_eq_of_fixed ht (by omega : t ≤ S.singlesDepth x - 1)]
  /-- Step 2: no cell is confirmed in round $R+1$, $R=D_{\mathrm s}$, so
  $\mathsf H(C_R)=C_R$ and $\mathsf E(C_R)=C_R$ for $C_R=\mathsf E(\Phi^R(G))$, hence
  $\Phi^{R+2}(G)=\Phi^{R+1}(G)=C_R$. -/
  have hup : S.Phi^[S.singlesDepth x + 1 + 1] (givens x) =
      S.Phi^[S.singlesDepth x + 1] (givens x) := by
    have hconf := S.confirmed_eq_of_singlesDepth_le ha (Nat.le_succ (S.singlesDepth x))
    rw [S.confirmed_eq, S.confirmed_eq, Function.iterate_succ_apply'] at hconf
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact S.phi_phi_eq_of_isSingle ha.1 (S.phi_iterate_sound ha _).1 fun c hc =>
      hconf.subset hc
  /-- Step 3: the first stationary loop is therefore $D_{\mathrm s}$ or
  $D_{\mathrm s}+1$. -/
  by_cases hD : S.Phi^[S.singlesDepth x + 1] (givens x) = S.Phi^[S.singlesDepth x] (givens x)
  · exact Or.inl ⟨hD, hlow⟩
  · refine Or.inr ⟨hup, fun t ht => ?_⟩
    rcases (hlow t ht).eq_or_lt with h | h
    · exact absurd (h ▸ ht) hD
    · exact h

end UnitSystem

end LoopTransformer
