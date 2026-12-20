import LoopTransformer.Rules.Order

/-!
# Sequential sweeps and the synchronous update

Generalization of Theorem `thm:order` and of the comparison between the loop map
`Φ = 𝖧 ∘ 𝖤` and the synchronous update of `{𝖤, 𝖧}` (Theorem `thm:block`, part 2) to an
arbitrary family of rules.

* A run that applies every rule at least once in each of `t` consecutive windows contains
  the synchronous iterate `Γ^t` (`syncIter_subset_seqRun_of_windows`). Together with
  `seqRun_subset_syncIter` (`E_j ⊆ Γ^j`) this gives a rate for the convergence of fair
  runs: the closure is reached after `D(x)` windows (`seqRun_eq_ruleClosure_of_windows`).
* For a list `l` that contains every index, one loop of the sweep
  `ρ_{i_m} ∘ ⋯ ∘ ρ_{i₁}` does at least as much as one synchronous round and at most as
  much as `|l|` rounds: `Γ^t ⊆ (sweep)^t ⊆ Γ^{|l| t}` (`syncIter_subset_sweep_iterate`).
  Hence the two closures agree (`ruleClosure_sweep`) and the number `L` of loops of the
  sweep satisfies `L ≤ D ≤ |l| L` (`depth_sweep`).

No finiteness is needed except for the statements about the depth.
-/

namespace LoopTransformer

variable {U : Type*} {ι : Type*} {T : Set U} {ρ : ι → Set U → Set U} {E₀ : Set U}

/-- **`thm:order` (d), windows.** If every index occurs in each of the windows
`[n s, n (s+1))`, the sequential run at time `n t` contains the synchronous iterate
`Γ^t`. -/
@[blueprint "thm:order-d"
  (statement := /-- Let $0\le n_0\le n_1\le\cdots$ be times such that every index occurs
  among $k_{n_s+1},\dots,k_{n_{s+1}}$ for every $s$ (each window applies every rule at
  least once). Then $\Gamma^t\subseteq E_{n_t}$ for every $t$. -/)]
theorem syncIter_subset_seqRun_of_windows (hρ : ∀ k, IsRule T (ρ k)) (hE₀ : E₀ ⊆ T)
    {k : ℕ → ι} {n : ℕ → ℕ}
    (hwin : ∀ s : ℕ, ∀ i : ι, ∃ m, n s ≤ m ∧ m < n (s + 1) ∧ k m = i) (t : ℕ) :
    syncIter ρ E₀ t ⊆ seqRun ρ k E₀ (n t) := by
  induction t with
  | zero =>
      rw [syncIter_zero]
      exact (seqRun_mono hρ hE₀ k) (Nat.zero_le (n 0))
  | succ t ih =>
      intro x hx
      rw [syncIter_succ] at hx
      change x ∈ ⋃ i, ρ i (syncIter ρ E₀ t) at hx
      rw [Set.mem_iUnion] at hx
      obtain ⟨i, hi⟩ := hx
      obtain ⟨m, hnm, hmn, hkm⟩ := hwin t i
      have h1 : syncIter ρ E₀ t ⊆ seqRun ρ k E₀ m :=
        ih.trans ((seqRun_mono hρ hE₀ k) hnm)
      have h2 : ρ i (syncIter ρ E₀ t) ⊆ ρ i (seqRun ρ k E₀ m) :=
        (hρ i).monotone h1 (seqRun_subset_true hρ hE₀ k m)
      have h3 : ρ i (seqRun ρ k E₀ m) = seqRun ρ k E₀ (m + 1) := by
        rw [← hkm]; rfl
      have h4 : seqRun ρ k E₀ (m + 1) ⊆ seqRun ρ k E₀ (n (t + 1)) :=
        (seqRun_mono hρ hE₀ k) (Nat.succ_le_of_lt hmn)
      exact h4 (h3 ▸ h2 hi)

/-- **`thm:order` (d), rate.** On a finite set of facts, a run that applies every rule in
each window has reached the closure after `D(x)` windows, and stays there. -/
@[blueprint "thm:order-d-closure"
  (statement := /-- On a finite set of facts, under the assumption of
  Theorem~\ref{thm:order-d}, $E_j=\Gamma^\infty$ for every $j\ge n_{D(x)}$: a run whose
  windows have length at most $w$ reaches the closure within $w\,D(x)$ steps. -/)]
theorem seqRun_eq_ruleClosure_of_windows [Finite U] (hρ : ∀ k, IsRule T (ρ k))
    (hE₀ : E₀ ⊆ T) {k : ℕ → ι} {n : ℕ → ℕ}
    (hwin : ∀ s : ℕ, ∀ i : ι, ∃ m, n s ≤ m ∧ m < n (s + 1) ∧ k m = i) {j : ℕ}
    (hj : n (depth ρ E₀) ≤ j) :
    seqRun ρ k E₀ j = ruleClosure ρ E₀ := by
  have : Nonempty ι := ⟨k 0⟩
  have hD : syncIter ρ E₀ (depth ρ E₀) = ruleClosure ρ E₀ :=
    (syncIter_eq_ruleClosure_iff hρ hE₀ (depth ρ E₀)).2 le_rfl
  apply Set.Subset.antisymm
  · calc seqRun ρ k E₀ j ⊆ syncIter ρ E₀ j := seqRun_subset_syncIter hρ hE₀ k j
      _ ⊆ ruleClosure ρ E₀ := syncIter_subset_ruleClosure ρ E₀ j
  · calc ruleClosure ρ E₀ = syncIter ρ E₀ (depth ρ E₀) := hD.symm
      _ ⊆ seqRun ρ k E₀ (n (depth ρ E₀)) :=
          syncIter_subset_seqRun_of_windows hρ hE₀ hwin (depth ρ E₀)
      _ ⊆ seqRun ρ k E₀ j := seqRun_mono hρ hE₀ k hj

/-- A sweep of rules is a rule. -/
@[blueprint "lem:sweep-rule"
  (statement := /-- A sweep of rules is again a rule (inflationary, monotone and sound on
  the sound states). -/)]
theorem sweep_isRule (hρ : ∀ k, IsRule T (ρ k)) (l : List ι) : IsRule T (sweep ρ l) := by
  induction l with
  | nil =>
    refine ⟨?_, ?_, ?_⟩
    · intro E _; exact le_refl E
    · intro E E' h _; exact h
    · intro E h; exact h
  | cons i l ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro E hE
      exact ((hρ i).inflationary hE).trans (ih.inflationary ((hρ i).sound hE))
    · intro E E' hEE' hE'
      exact ih.monotone ((hρ i).monotone hEE' hE') ((hρ i).sound hE')
    · intro E hE
      exact ih.sound ((hρ i).sound hE)

/-- One sweep along a list that contains every index does at least as much as one
synchronous round. -/
@[blueprint "lem:sync-subset-sweep"
  (statement := /-- If the list contains every index, then
  $\Gamma(E)\subseteq\rho_{i_m}\circ\dots\circ\rho_{i_1}(E)$ for every sound state $E$. -/)]
private theorem rule_subset_sweep_aux (hρ : ∀ k, IsRule T (ρ k)) :
    ∀ (l : List ι) (i : ι), i ∈ l → ∀ {E : Set U}, E ⊆ T → ρ i E ⊆ sweep ρ l E := by
  intro l
  induction l with
  | nil => intro i hi; cases hi
  | cons j l ih =>
    intro i hi E hE
    simp only [List.mem_cons] at hi
    rcases hi with h | hi
    · rw [h]
      exact (sweep_isRule hρ l).inflationary ((hρ j).sound hE)
    · have h1 : ρ i E ⊆ ρ i (ρ j E) :=
        (hρ i).monotone ((hρ j).inflationary hE) ((hρ j).sound hE)
      have h2 : ρ i (ρ j E) ⊆ sweep ρ l (ρ j E) :=
        ih i hi ((hρ j).sound hE)
      exact h1.trans h2

theorem syncUpdate_subset_sweep (hρ : ∀ k, IsRule T (ρ k)) {l : List ι} (hl : ∀ i, i ∈ l)
    {E : Set U} (hE : E ⊆ T) : syncUpdate ρ E ⊆ sweep ρ l E := by
  intro x hx
  simp only [syncUpdate, Set.mem_iUnion] at hx
  obtain ⟨i, hi⟩ := hx
  exact rule_subset_sweep_aux hρ l i (hl i) hE hi

/-- One sweep along a list of length `m` does at most as much as `m` synchronous rounds. -/
@[blueprint "lem:sweep-subset-sync"
  (statement := /-- For every list of length $m$ and every sound state $E$,
  $\rho_{i_m}\circ\dots\circ\rho_{i_1}(E)\subseteq\Gamma^m(E)$. -/)]
private theorem syncUpdate_iterate_subset_true (hρ : ∀ k, IsRule T (ρ k)) (B : Set U)
    (hB : B ⊆ T) (n : ℕ) : (syncUpdate ρ)^[n] B ⊆ T := by
  induction n generalizing B with
  | zero => simpa using hB
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact syncUpdate_subset_true hρ (ih B hB)

private theorem syncUpdate_iterate_mono (hρ : ∀ k, IsRule T (ρ k)) (A B : Set U)
    (hAB : A ⊆ B) (hB : B ⊆ T) (n : ℕ) :
    (syncUpdate ρ)^[n] A ⊆ (syncUpdate ρ)^[n] B := by
  induction n generalizing A B with
  | zero => simpa using hAB
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact syncUpdate_mono hρ (ih A B hAB hB) (syncUpdate_iterate_subset_true hρ B hB n)

theorem sweep_subset_syncUpdate_iterate (hρ : ∀ k, IsRule T (ρ k)) (l : List ι)
    {E : Set U} (hE : E ⊆ T) : sweep ρ l E ⊆ (syncUpdate ρ)^[l.length] E := by
  induction l generalizing E with
  | nil => simp [sweep]
  | cons j l ih =>
    change sweep ρ l (ρ j E) ⊆ (syncUpdate ρ)^[l.length + 1] E
    have hρj : ρ j E ⊆ T := (hρ j).sound hE
    have h1 : sweep ρ l (ρ j E) ⊆ (syncUpdate ρ)^[l.length] (ρ j E) :=
      ih (E := ρ j E) hρj
    have h2 : (syncUpdate ρ)^[l.length] (ρ j E) ⊆
        (syncUpdate ρ)^[l.length] (syncUpdate ρ E) :=
      syncUpdate_iterate_mono hρ (ρ j E) (syncUpdate ρ E)
        (rule_subset_syncUpdate ρ j E) (syncUpdate_subset_true hρ hE) l.length
    have h3 : (syncUpdate ρ)^[l.length] (syncUpdate ρ E) =
        (syncUpdate ρ)^[l.length + 1] E :=
      (Function.iterate_succ_apply (syncUpdate ρ) l.length E).symm
    exact h1.trans (h2.trans (le_of_eq h3))

/-- **Sweeps and synchronous rounds.** `Γ^t ⊆ (sweep)^t ⊆ Γ^{|l| t}`. -/
@[blueprint "thm:sweep-sandwich"
  (statement := /-- Let $\Psi=\rho_{i_m}\circ\dots\circ\rho_{i_1}$ be the sweep along a
  list that contains every index. Then
  $\Gamma^t(E_0)\subseteq\Psi^t(E_0)\subseteq\Gamma^{mt}(E_0)$ for every $t$. -/)]
theorem syncIter_subset_sweep_iterate (hρ : ∀ k, IsRule T (ρ k)) (hE₀ : E₀ ⊆ T)
    {l : List ι} (hl : ∀ i, i ∈ l) (t : ℕ) :
    syncIter ρ E₀ t ⊆ (sweep ρ l)^[t] E₀ ∧
      (sweep ρ l)^[t] E₀ ⊆ syncIter ρ E₀ (l.length * t) := by
  have hΨ : IsRule T (sweep ρ l) := sweep_isRule hρ l
  have hΨsound : ∀ t, (sweep ρ l)^[t] E₀ ⊆ T := by
    intro t
    induction t with
    | zero => simpa using hE₀
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact hΨ.sound ih
  have hΓsound : ∀ t, syncIter ρ E₀ t ⊆ T := fun t => syncIter_subset_true hρ hE₀ t
  induction t with
  | zero =>
    refine ⟨?_, ?_⟩ <;> simp [syncIter_zero]
  | succ t ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [syncIter_succ, Function.iterate_succ_apply']
      exact (syncUpdate_mono hρ ih1 (hΨsound t)).trans
        (syncUpdate_subset_sweep hρ hl (hΨsound t))
    · rw [Function.iterate_succ_apply']
      have hmono : sweep ρ l ((sweep ρ l)^[t] E₀) ⊆
          sweep ρ l (syncIter ρ E₀ (l.length * t)) :=
        hΨ.monotone ih2 (hΓsound (l.length * t))
      have hstep : sweep ρ l (syncIter ρ E₀ (l.length * t)) ⊆
          (syncUpdate ρ)^[l.length] (syncIter ρ E₀ (l.length * t)) :=
        sweep_subset_syncUpdate_iterate hρ l (hΓsound (l.length * t))
      have hiter : (syncUpdate ρ)^[l.length] (syncIter ρ E₀ (l.length * t)) =
          syncIter ρ E₀ (l.length * (t + 1)) := by
        change (syncUpdate ρ)^[l.length] ((syncUpdate ρ)^[l.length * t] E₀) =
          (syncUpdate ρ)^[l.length * (t + 1)] E₀
        rw [← Function.iterate_add_apply (syncUpdate ρ) l.length (l.length * t) E₀]
        rw [show l.length + l.length * t = l.length * (t + 1) by
          rw [Nat.add_comm, Nat.mul_succ]]
      exact hmono.trans (hstep.trans (le_of_eq hiter))

/-- The closure of the one-rule family of a sweep is the closure of the family. -/
@[blueprint "lem:closure-sweep"
  (statement := /-- The closure under the sweep along a list that contains every index is
  the closure $\Gamma^\infty$ of the family. -/)]
private lemma syncUpdate_unit {U : Type*} (f : Set U → Set U) (E : Set U) :
    syncUpdate (fun _ : Unit => f) E = f E := by
  ext x
  simp only [syncUpdate, Set.mem_iUnion]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩

private lemma syncIter_unit {U : Type*} (f : Set U → Set U) (E₀ : Set U) (t : ℕ) :
    syncIter (fun _ : Unit => f) E₀ t = f^[t] E₀ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [syncIter_succ, ih, syncUpdate_unit, Function.iterate_succ_apply']

theorem ruleClosure_sweep (hρ : ∀ k, IsRule T (ρ k)) (hE₀ : E₀ ⊆ T)
    {l : List ι} (hl : ∀ i, i ∈ l) :
    ruleClosure (fun _ : Unit => sweep ρ l) E₀ = ruleClosure ρ E₀ := by
  apply le_antisymm
  · intro x hx
    simp only [ruleClosure, Set.mem_iUnion] at hx ⊢
    obtain ⟨t, ht⟩ := hx
    rw [syncIter_unit] at ht
    exact ⟨l.length * t, (syncIter_subset_sweep_iterate hρ hE₀ hl t).2 ht⟩
  · intro x hx
    simp only [ruleClosure, Set.mem_iUnion] at hx ⊢
    obtain ⟨t, ht⟩ := hx
    exact ⟨t, by rw [syncIter_unit]; exact (syncIter_subset_sweep_iterate hρ hE₀ hl t).1 ht⟩

/-- **Loops of a sweep and depth.** With `L` the number of loops until the sweep is
stationary (the depth of the one-rule family of the sweep) and `D` the depth of the family:
`L ≤ D ≤ |l| L`. -/
@[blueprint "thm:sweep-depth"
  (statement := /-- On a finite set of facts, let $L$ be the number of loops until the
  sweep along a list of length $m$ that contains every index is stationary, and $D$ the
  depth of the family. Then $L\le D\le mL$. -/)]
theorem depth_sweep [Finite U] [Nonempty ι] (hρ : ∀ k, IsRule T (ρ k)) (hE₀ : E₀ ⊆ T)
    {l : List ι} (hl : ∀ i, i ∈ l) :
    depth (fun _ : Unit => sweep ρ l) E₀ ≤ depth ρ E₀ ∧
      depth ρ E₀ ≤ l.length * depth (fun _ : Unit => sweep ρ l) E₀ := by
  have hΨrule : IsRule T (sweep ρ l) := sweep_isRule hρ l
  have hsync_sweep : ∀ t, syncIter (fun _ : Unit => sweep ρ l) E₀ t = (sweep ρ l)^[t] E₀ := by
    intro t
    change (syncUpdate (fun _ : Unit => sweep ρ l))^[t] E₀ = (sweep ρ l)^[t] E₀
    have : syncUpdate (fun _ : Unit => sweep ρ l) = sweep ρ l := by
      funext E
      simp [syncUpdate, Set.iUnion_const]
    rw [this]
  have hfix : ∀ l : List ι, sweep ρ l (ruleClosure ρ E₀) = ruleClosure ρ E₀ := by
    intro l
    induction l with
    | nil => simp [sweep]
    | cons i l ih =>
      change sweep ρ l (ρ i (ruleClosure ρ E₀)) = ruleClosure ρ E₀
      rw [rule_ruleClosure_eq hρ hE₀ i]
      exact ih
  have hD_closure : syncIter ρ E₀ (depth ρ E₀) = ruleClosure ρ E₀ :=
    (syncIter_eq_ruleClosure_iff hρ hE₀ (depth ρ E₀)).mpr (le_refl _)
  have hPsiD_eq : (sweep ρ l)^[depth ρ E₀] E₀ = ruleClosure ρ E₀ := by
    have h1 : syncIter ρ E₀ (depth ρ E₀) ⊆ (sweep ρ l)^[depth ρ E₀] E₀ :=
      (syncIter_subset_sweep_iterate hρ hE₀ hl (depth ρ E₀)).1
    have h2 : (sweep ρ l)^[depth ρ E₀] E₀ ⊆ syncIter ρ E₀ (l.length * depth ρ E₀) :=
      (syncIter_subset_sweep_iterate hρ hE₀ hl (depth ρ E₀)).2
    have h3 : syncIter ρ E₀ (l.length * depth ρ E₀) ⊆ ruleClosure ρ E₀ :=
      syncIter_subset_ruleClosure ρ E₀ _
    apply Set.Subset.antisymm
    · exact h2.trans h3
    · rw [← hD_closure]
      exact h1
  have hPsi_succ : (sweep ρ l)^[depth ρ E₀ + 1] E₀ = (sweep ρ l)^[depth ρ E₀] E₀ := by
    rw [Function.iterate_succ_apply', hPsiD_eq, hfix l]
  have hL_le_D : depth (fun _ : Unit => sweep ρ l) E₀ ≤ depth ρ E₀ := by
    apply (syncIter_succ_eq_iff (ρ := fun _ : Unit => sweep ρ l) (T := T) (E₀ := E₀)
      (fun _ => hΨrule) hE₀ (depth ρ E₀)).mp
    rw [hsync_sweep (depth ρ E₀ + 1), hsync_sweep (depth ρ E₀)]
    exact hPsi_succ
  have hPsiL_eq : (sweep ρ l)^[depth (fun _ : Unit => sweep ρ l) E₀] E₀ =
      ruleClosure ρ E₀ := by
    have h1 : syncIter (fun _ : Unit => sweep ρ l) E₀
        (depth (fun _ : Unit => sweep ρ l) E₀) =
        ruleClosure (fun _ : Unit => sweep ρ l) E₀ :=
      (syncIter_eq_ruleClosure_iff (ρ := fun _ : Unit => sweep ρ l) (T := T) (E₀ := E₀)
        (fun _ => hΨrule) hE₀ (depth (fun _ : Unit => sweep ρ l) E₀)).mpr (le_refl _)
    rw [hsync_sweep (depth (fun _ : Unit => sweep ρ l) E₀)] at h1
    rw [ruleClosure_sweep hρ hE₀ hl] at h1
    exact h1
  have hGamma_eq : syncIter ρ E₀ (l.length * depth (fun _ : Unit => sweep ρ l) E₀) =
      ruleClosure ρ E₀ := by
    have h1 : syncIter ρ E₀ (depth (fun _ : Unit => sweep ρ l) E₀) ⊆
        (sweep ρ l)^[depth (fun _ : Unit => sweep ρ l) E₀] E₀ :=
      (syncIter_subset_sweep_iterate hρ hE₀ hl (depth (fun _ : Unit => sweep ρ l) E₀)).1
    have h2 : (sweep ρ l)^[depth (fun _ : Unit => sweep ρ l) E₀] E₀ ⊆
        syncIter ρ E₀ (l.length * depth (fun _ : Unit => sweep ρ l) E₀) :=
      (syncIter_subset_sweep_iterate hρ hE₀ hl (depth (fun _ : Unit => sweep ρ l) E₀)).2
    have h3 : syncIter ρ E₀ (l.length * depth (fun _ : Unit => sweep ρ l) E₀) ⊆
        ruleClosure ρ E₀ :=
      syncIter_subset_ruleClosure ρ E₀ _
    apply Set.Subset.antisymm
    · exact h3
    · rw [← hPsiL_eq]
      exact h2
  have hD_le : depth ρ E₀ ≤ l.length * depth (fun _ : Unit => sweep ρ l) E₀ :=
    (syncIter_eq_ruleClosure_iff hρ hE₀
      (l.length * depth (fun _ : Unit => sweep ρ l) E₀)).mp hGamma_eq
  exact ⟨hL_le_D, hD_le⟩

end LoopTransformer
