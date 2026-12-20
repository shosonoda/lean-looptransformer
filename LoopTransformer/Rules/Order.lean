import LoopTransformer.Rules.Defs

/-!
# One map and depth (Theorem `thm:order`)

Order independence of rule application (Apt 1999, Theorem 2.1, for part (a)), the
synchronous iteration dominates every sequential run (part (b)), and the bound on the depth
(part (c)). The first half of the file is the toolkit about the synchronous iterates that
the other modules use.
-/

namespace LoopTransformer

variable {U : Type*} {ι : Type*} {T : Set U} {ρ : ι → Set U → Set U} {E₀ : Set U}

/-! ## Toolkit -/

@[blueprint "lem:sync-iter-zero"
  (statement := /-- $\Gamma^0(E_0)=E_0$. -/)]
theorem syncIter_zero (ρ : ι → Set U → Set U) (E₀ : Set U) : syncIter ρ E₀ 0 = E₀ := rfl

@[blueprint "lem:sync-iter-succ"
  (statement := /-- $\Gamma^{t+1}(E_0)=\Gamma(\Gamma^t(E_0))$ for every $t$. -/)]
theorem syncIter_succ (ρ : ι → Set U → Set U) (E₀ : Set U) (t : ℕ) :
    syncIter ρ E₀ (t + 1) = syncUpdate ρ (syncIter ρ E₀ t) :=
  Function.iterate_succ_apply' _ _ _

/-- Each rule of the family is below the synchronous update. -/
@[blueprint "lem:rule-subset-sync-update"
  (statement := /-- For every index $k$ and every state $E$,
  $\rho_k(E)\subseteq\Gamma(E)$. -/)]
theorem rule_subset_syncUpdate (ρ : ι → Set U → Set U) (k : ι) (E : Set U) :
    ρ k E ⊆ syncUpdate ρ E :=
  Set.subset_iUnion (fun k => ρ k E) k

/-- The synchronous update maps sound states to sound states (also for an empty family). -/
@[blueprint "lem:sync-update-subset-true"
  (statement := /-- Let every $\rho_k$ be a rule (the family may be empty). If
  $E\subseteq\mathcal T$, then $\Gamma(E)\subseteq\mathcal T$. -/)]
theorem syncUpdate_subset_true (hρ : ∀ k, IsRule T (ρ k)) {E : Set U} (hE : E ⊆ T) :
    syncUpdate ρ E ⊆ T :=
  Set.iUnion_subset fun k => (hρ k).sound hE

/-- The synchronous update is monotone on the sound states (also for an empty family). -/
@[blueprint "lem:sync-update-mono"
  (statement := /-- Let every $\rho_k$ be a rule (the family may be empty). If
  $E\subseteq E'\subseteq\mathcal T$, then $\Gamma(E)\subseteq\Gamma(E')$. -/)]
theorem syncUpdate_mono (hρ : ∀ k, IsRule T (ρ k)) {E E' : Set U} (hEE' : E ⊆ E')
    (hE' : E' ⊆ T) : syncUpdate ρ E ⊆ syncUpdate ρ E' :=
  Set.iUnion_mono fun k => (hρ k).monotone hEE' hE'

/-- The synchronous update of a nonempty family of rules is again a rule. -/
@[blueprint "lem:sync-update-rule"
  (statement := /-- The synchronous update $\Gamma$ of a (nonempty) family of rules is
  again inflationary, monotone and sound. -/)]
theorem syncUpdate_isRule [Nonempty ι] (hρ : ∀ k, IsRule T (ρ k)) :
    IsRule T (syncUpdate ρ) := by
  refine ⟨fun E hE => ?_, fun E E' hEE' hE' => syncUpdate_mono hρ hEE' hE',
    fun E hE => syncUpdate_subset_true hρ hE⟩
  exact ((hρ (Classical.arbitrary ι)).inflationary hE).trans (rule_subset_syncUpdate ρ _ E)

/-- The synchronous iterates are sound. -/
@[blueprint "lem:sync-iter-subset-true"
  (statement := /-- Let every $\rho_k$ be a rule and $E_0\subseteq\mathcal T$. Then
  $\Gamma^t(E_0)\subseteq\mathcal T$ for every $t$. -/)]
theorem syncIter_subset_true (hρ : ∀ k, IsRule T (ρ k)) (hE₀ : E₀ ⊆ T) (t : ℕ) :
    syncIter ρ E₀ t ⊆ T := by
  induction t with
  | zero => exact hE₀
  | succ t ih =>
    rw [syncIter_succ]
    exact syncUpdate_subset_true hρ ih

/-- The synchronous iterates increase. -/
@[blueprint "lem:sync-iter-mono"
  (statement := /-- Let $(\rho_k)_k$ be a nonempty family of rules and
  $E_0\subseteq\mathcal T$. Then $\Gamma^s(E_0)\subseteq\Gamma^t(E_0)$ for $s\le t$. -/)]
theorem syncIter_mono [Nonempty ι] (hρ : ∀ k, IsRule T (ρ k)) (hE₀ : E₀ ⊆ T) :
    Monotone (syncIter ρ E₀) := by
  refine monotone_nat_of_le_succ fun t => ?_
  rw [syncIter_succ]
  exact (syncUpdate_isRule hρ).inflationary (syncIter_subset_true hρ hE₀ t)

/-- The synchronous iterates are monotone in the initial state. -/
@[blueprint "lem:sync-iter-mono-init"
  (statement := /-- Let every $\rho_k$ be a rule. If $E\subseteq E'\subseteq\mathcal T$,
  then $\Gamma^t(E)\subseteq\Gamma^t(E')$ for every $t$. -/)]
theorem syncIter_mono_init (hρ : ∀ k, IsRule T (ρ k)) {E E' : Set U} (hEE' : E ⊆ E')
    (hE' : E' ⊆ T) (t : ℕ) : syncIter ρ E t ⊆ syncIter ρ E' t := by
  induction t with
  | zero => exact hEE'
  | succ t ih =>
    rw [syncIter_succ, syncIter_succ]
    exact syncUpdate_mono hρ ih (syncIter_subset_true hρ hE' t)

@[blueprint "lem:sync-iter-subset-rule-closure"
  (statement := /-- $\Gamma^t(E_0)\subseteq\Gamma^\infty(E_0)$ for every $t$. -/)]
theorem syncIter_subset_ruleClosure (ρ : ι → Set U → Set U) (E₀ : Set U) (t : ℕ) :
    syncIter ρ E₀ t ⊆ ruleClosure ρ E₀ :=
  Set.subset_iUnion (syncIter ρ E₀) t

/-- The closure is sound. -/
@[blueprint "lem:rule-closure-subset-true"
  (statement := /-- Let every $\rho_k$ be a rule and $E_0\subseteq\mathcal T$. Then
  $\Gamma^\infty(E_0)\subseteq\mathcal T$. -/)]
theorem ruleClosure_subset_true (hρ : ∀ k, IsRule T (ρ k)) (hE₀ : E₀ ⊆ T) :
    ruleClosure ρ E₀ ⊆ T :=
  Set.iUnion_subset fun t => syncIter_subset_true hρ hE₀ t

/-- On a finite set of facts the synchronous iteration becomes stationary. -/
@[blueprint "lem:exists-sync-iter-succ-eq"
  (statement := /-- Let $U$ be finite, $(\rho_k)_k$ a nonempty family of rules and
  $E_0\subseteq\mathcal T$. Then $\Gamma^{t+1}(E_0)=\Gamma^t(E_0)$ for some $t$. -/)]
theorem exists_syncIter_succ_eq [Finite U] [Nonempty ι] (hρ : ∀ k, IsRule T (ρ k))
    (hE₀ : E₀ ⊆ T) : ∃ t, syncIter ρ E₀ (t + 1) = syncIter ρ E₀ t := by
  obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition
    (⟨syncIter ρ E₀, syncIter_mono hρ hE₀⟩ : ℕ →o Set U)
  exact ⟨n, (hn (n + 1) n.le_succ).symm⟩

/-- Once the synchronous iteration is stationary at `s`, it stays at `Γ^s` forever. -/
@[blueprint "lem:sync-iter-eq-of-succ-eq"
  (statement := /-- If $\Gamma^{s+1}(E_0)=\Gamma^s(E_0)$, then
  $\Gamma^t(E_0)=\Gamma^s(E_0)$ for every $t\ge s$. -/)]
theorem syncIter_eq_of_succ_eq {s : ℕ} (hs : syncIter ρ E₀ (s + 1) = syncIter ρ E₀ s)
    {t : ℕ} (hst : s ≤ t) : syncIter ρ E₀ t = syncIter ρ E₀ s := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ t hst ih => rw [syncIter_succ, ih, ← syncIter_succ, hs]

/-- The depth is attained: the iteration is stationary at the depth. -/
@[blueprint "lem:sync-iter-depth-succ"
  (statement := /-- Let $U$ be finite, $(\rho_k)_k$ a nonempty family of rules and
  $E_0\subseteq\mathcal T$. Then $\Gamma^{D(x)+1}(E_0)=\Gamma^{D(x)}(E_0)$. -/)]
theorem syncIter_depth_succ [Finite U] [Nonempty ι] (hρ : ∀ k, IsRule T (ρ k))
    (hE₀ : E₀ ⊆ T) : syncIter ρ E₀ (depth ρ E₀ + 1) = syncIter ρ E₀ (depth ρ E₀) :=
  Nat.sInf_mem (s := {t | syncIter ρ E₀ (t + 1) = syncIter ρ E₀ t})
    (exists_syncIter_succ_eq hρ hE₀)

/-- The iteration is stationary at `t` exactly from the depth on. -/
@[blueprint "lem:sync-iter-succ-eq-iff"
  (statement := /-- Let $U$ be finite, $(\rho_k)_k$ a nonempty family of rules and
  $E_0\subseteq\mathcal T$. Then $\Gamma^{t+1}(E_0)=\Gamma^t(E_0)$ if and only if
  $D(x)\le t$. -/)]
theorem syncIter_succ_eq_iff [Finite U] [Nonempty ι] (hρ : ∀ k, IsRule T (ρ k))
    (hE₀ : E₀ ⊆ T) (t : ℕ) :
    syncIter ρ E₀ (t + 1) = syncIter ρ E₀ t ↔ depth ρ E₀ ≤ t := by
  refine ⟨fun h => Nat.sInf_le h, fun h => ?_⟩
  have hd := syncIter_depth_succ hρ hE₀
  exact (syncIter_eq_of_succ_eq hd (h.trans t.le_succ)).trans (syncIter_eq_of_succ_eq hd h).symm

/-- The iterate equals the closure exactly from the depth on. -/
@[blueprint "lem:sync-iter-eq-rule-closure-iff"
  (statement := /-- Let $U$ be finite, $(\rho_k)_k$ a nonempty family of rules and
  $E_0\subseteq\mathcal T$. Then $\Gamma^t(E_0)=\Gamma^\infty(E_0)$ if and only if
  $D(x)\le t$. -/)]
theorem syncIter_eq_ruleClosure_iff [Finite U] [Nonempty ι] (hρ : ∀ k, IsRule T (ρ k))
    (hE₀ : E₀ ⊆ T) (t : ℕ) :
    syncIter ρ E₀ t = ruleClosure ρ E₀ ↔ depth ρ E₀ ≤ t := by
  have hmono := syncIter_mono hρ hE₀
  constructor
  · intro h
    rw [← syncIter_succ_eq_iff hρ hE₀]
    refine Set.Subset.antisymm ?_ (hmono t.le_succ)
    rw [h]
    exact syncIter_subset_ruleClosure ρ E₀ (t + 1)
  · intro h
    refine Set.Subset.antisymm (syncIter_subset_ruleClosure ρ E₀ t)
      (Set.iUnion_subset fun s => ?_)
    rcases le_total s t with hst | hts
    · exact hmono hst
    · have hd := syncIter_depth_succ hρ hE₀
      exact ((syncIter_eq_of_succ_eq hd (h.trans hts)).trans
        (syncIter_eq_of_succ_eq hd h).symm).subset

/-- The closure is a fixed point of every rule of the family. -/
@[blueprint "lem:rule-rule-closure-eq"
  (statement := /-- Let $U$ be finite, $(\rho_k)_k$ a nonempty family of rules and
  $E_0\subseteq\mathcal T$. Then $\rho_k(\Gamma^\infty(E_0))=\Gamma^\infty(E_0)$ for
  every $k$. -/)]
theorem rule_ruleClosure_eq [Finite U] [Nonempty ι] (hρ : ∀ k, IsRule T (ρ k))
    (hE₀ : E₀ ⊆ T) (k : ι) : ρ k (ruleClosure ρ E₀) = ruleClosure ρ E₀ := by
  refine Set.Subset.antisymm ?_ ((hρ k).inflationary (ruleClosure_subset_true hρ hE₀))
  rw [← (syncIter_eq_ruleClosure_iff hρ hE₀ _).2 le_rfl]
  exact (rule_subset_syncUpdate ρ k _).trans
    ((syncIter_succ ρ E₀ _).symm.trans (syncIter_depth_succ hρ hE₀)).subset

/-- The closure is the least sound state that contains `E₀` and is closed under the
rules. -/
@[blueprint "lem:rule-closure-subset-of-closed"
  (statement := /-- Let every $\rho_k$ be a rule. If $E_0\subseteq E\subseteq\mathcal T$
  and $\rho_k(E)\subseteq E$ for every $k$, then $\Gamma^\infty(E_0)\subseteq E$. -/)]
theorem ruleClosure_subset_of_closed (hρ : ∀ k, IsRule T (ρ k)) {E : Set U} (hE₀E : E₀ ⊆ E)
    (hE : E ⊆ T) (hclosed : ∀ k, ρ k E ⊆ E) : ruleClosure ρ E₀ ⊆ E := by
  refine Set.iUnion_subset fun t => ?_
  induction t with
  | zero => exact hE₀E
  | succ t ih =>
    rw [syncIter_succ]
    exact Set.iUnion_subset fun k => ((hρ k).monotone ih hE).trans (hclosed k)

/-- The sequential run is sound. -/
@[blueprint "lem:seq-run-subset-true"
  (statement := /-- Let every $\rho_k$ be a rule and $E_0\subseteq\mathcal T$. For every
  sequence of indices, fair or not, the sequential run satisfies
  $E_j\subseteq\mathcal T$ for every $j$. -/)]
theorem seqRun_subset_true (hρ : ∀ k, IsRule T (ρ k)) (hE₀ : E₀ ⊆ T) (k : ℕ → ι) (j : ℕ) :
    seqRun ρ k E₀ j ⊆ T := by
  induction j with
  | zero => exact hE₀
  | succ j ih => exact (hρ (k j)).sound ih

/-- The sequential run increases. -/
@[blueprint "lem:seq-run-mono"
  (statement := /-- Let every $\rho_k$ be a rule and $E_0\subseteq\mathcal T$. For every
  sequence of indices, fair or not, the sequential run increases:
  $E_i\subseteq E_j$ for $i\le j$. -/)]
theorem seqRun_mono (hρ : ∀ k, IsRule T (ρ k)) (hE₀ : E₀ ⊆ T) (k : ℕ → ι) :
    Monotone (seqRun ρ k E₀) :=
  monotone_nat_of_le_succ fun j => (hρ (k j)).inflationary (seqRun_subset_true hρ hE₀ k j)

/-! ## Theorem `thm:order` -/

/-- **Theorem `thm:order` (b).** For every sequence of indices, fair or not, the sequential
run is contained in the synchronous iterate of the same number of steps. -/
@[blueprint "thm:order-b"
  (statement := /-- For every sequence of indices, fair or not, $E_j\subseteq\Gamma^j$:
  the synchronous iteration derives at least as many facts as any sequential run of the
  same number of steps. -/)]
theorem seqRun_subset_syncIter (hρ : ∀ k, IsRule T (ρ k)) (hE₀ : E₀ ⊆ T) (k : ℕ → ι)
    (j : ℕ) : seqRun ρ k E₀ j ⊆ syncIter ρ E₀ j := by
  induction j with
  | zero => exact subset_rfl
  | succ j ih =>
    /-- Step 1: by the induction hypothesis $E_j\subseteq\Gamma^j$ and monotonicity on the
    sound state $\Gamma^j$, $E_{j+1}=\rho_{k_j}(E_j)\subseteq\rho_{k_j}(\Gamma^j)$. -/
    have h1 : ρ (k j) (seqRun ρ k E₀ j) ⊆ ρ (k j) (syncIter ρ E₀ j) :=
      (hρ (k j)).monotone ih (syncIter_subset_true hρ hE₀ j)
    /-- Step 2: $\rho_{k_j}(\Gamma^j)\subseteq\Gamma(\Gamma^j)=\Gamma^{j+1}$. -/
    rw [syncIter_succ]
    exact h1.trans (rule_subset_syncUpdate ρ (k j) _)

/-- **Theorem `thm:order` (a)** (Apt 1999, Theorem 2.1). Along a fair sequence of indices
the sequential run stabilizes after finitely many steps at the closure; in particular the
limit does not depend on the sequence. -/
@[blueprint "thm:order-a"
  (statement := /-- If a sequence of indices $k_1,k_2,\dots$ is fair, then
  $E_j=\rho_{k_j}(E_{j-1})$ stabilizes after finitely many steps at $\Gamma^\infty$. In
  particular the limit does not depend on the sequence. -/)]
theorem seqRun_eventually_eq_ruleClosure [Finite U] (hρ : ∀ k, IsRule T (ρ k))
    (hE₀ : E₀ ⊆ T) {k : ℕ → ι} (hk : Fair k) :
    ∃ n, ∀ j, n ≤ j → seqRun ρ k E₀ j = ruleClosure ρ E₀ := by
  have hmono := seqRun_mono hρ hE₀ k
  /-- Step 1: the rules are inflationary on sound states, so $(E_j)$ increases; since $U$
  is finite it is constant from some $n$ on: $E_m=E_n=:E_*$ for $m\ge n$. -/
  obtain ⟨n, hn⟩ : ∃ n, ∀ m, n ≤ m → seqRun ρ k E₀ n = seqRun ρ k E₀ m :=
    WellFoundedGT.monotone_chain_condition (⟨seqRun ρ k E₀, hmono⟩ : ℕ →o Set U)
  /-- Step 2: by fairness every rule $\rho_i$ is applied at some step $m\ge n$, so
  $\rho_i(E_*)=\rho_{k_m}(E_m)=E_{m+1}=E_*$. -/
  have hclosed : ∀ i, ρ i (seqRun ρ k E₀ n) ⊆ seqRun ρ k E₀ n := by
    intro i
    obtain ⟨m, hnm, rfl⟩ := hk i n
    have h : ρ (k m) (seqRun ρ k E₀ n) = seqRun ρ k E₀ n :=
      calc ρ (k m) (seqRun ρ k E₀ n) = ρ (k m) (seqRun ρ k E₀ m) := by rw [hn m hnm]
        _ = seqRun ρ k E₀ (m + 1) := rfl
        _ = seqRun ρ k E₀ n := (hn (m + 1) (hnm.trans m.le_succ)).symm
    exact h.subset
  /-- Step 3: $E_*$ is sound, contains $E_0$ and is closed under the rules, so
  $\Gamma^\infty\subseteq E_*$; by part (b), $E_*=E_n\subseteq\Gamma^n\subseteq\Gamma^\infty$. -/
  have heq : seqRun ρ k E₀ n = ruleClosure ρ E₀ :=
    Set.Subset.antisymm
      ((seqRun_subset_syncIter hρ hE₀ k n).trans (syncIter_subset_ruleClosure ρ E₀ n))
      (ruleClosure_subset_of_closed hρ (hmono n.zero_le) (seqRun_subset_true hρ hE₀ k n)
        hclosed)
  exact ⟨n, fun j hj => (hn j hj).symm.trans heq⟩

/-- **Theorem `thm:order` (c).** The depth is at most the number of facts that the closure
adds to `E₀`, which is at most the number of facts. -/
@[blueprint "thm:order-c"
  (statement := /-- $D(x)\le|\Gamma^\infty\setminus E_0|\le|U_x|$. -/)]
theorem depth_le_ncard [Finite U] [Nonempty ι] (hρ : ∀ k, IsRule T (ρ k)) (hE₀ : E₀ ⊆ T) :
    depth ρ E₀ ≤ (ruleClosure ρ E₀ \ E₀).ncard ∧
      (ruleClosure ρ E₀ \ E₀).ncard ≤ Nat.card U := by
  have hmono := syncIter_mono hρ hE₀
  /-- Step 1: every round before the depth adds at least one fact, so by induction
  $t\le|\Gamma^t\setminus E_0|$ for all $t\le D(x)$. -/
  have hstep : ∀ t, t ≤ depth ρ E₀ → t ≤ (syncIter ρ E₀ t \ E₀).ncard := by
    intro t
    induction t with
    | zero => exact fun _ => Nat.zero_le _
    | succ t ih =>
      intro ht
      have hnot : ¬ syncIter ρ E₀ (t + 1) ⊆ syncIter ρ E₀ t := fun h =>
        absurd ((syncIter_succ_eq_iff hρ hE₀ t).1 (Set.Subset.antisymm h (hmono t.le_succ)))
          (by omega)
      obtain ⟨x, hx1, hx0⟩ := Set.not_subset.1 hnot
      have hss : syncIter ρ E₀ t \ E₀ ⊂ syncIter ρ E₀ (t + 1) \ E₀ :=
        Set.ssubset_iff_exists.2 ⟨Set.sdiff_subset_sdiff_left (hmono t.le_succ),
          x, ⟨hx1, fun hxE => hx0 (hmono t.zero_le hxE)⟩, fun h => hx0 h.1⟩
      exact (ih (by omega)).trans_lt (Set.ncard_lt_ncard hss)
  /-- Step 2: at $t=D(x)$ the iterate is the closure, which gives
  $D(x)\le|\Gamma^\infty\setminus E_0|$; the second bound holds for every subset of $U$. -/
  have hD := hstep _ le_rfl
  rw [(syncIter_eq_ruleClosure_iff hρ hE₀ _).2 le_rfl] at hD
  exact ⟨hD, Set.ncard_le_card _⟩

end LoopTransformer
