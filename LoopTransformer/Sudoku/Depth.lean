import LoopTransformer.Sudoku.Rules

/-!
# The number of loops and the depth

The number of loops that the map `Φ = 𝖧 ∘ 𝖤` needs is the depth (in the sense of
`Rules/Defs.lean`) of the one-rule family `{Φ}`. It equals the singles depth or the singles
depth plus one (`depth_phi_eq`), and it lies between half the depth of the two-rule family
`{𝖤, 𝖧}` and that depth (`depth_phi_le_depth_singlesRules`): one loop applies the two rules
one after the other, which a synchronous round of `{𝖤, 𝖧}` does in two steps.

The statements hold for every unit system with finitely many cells (`UnitSystem`); Sudoku is
the instance `Grid.units`.
-/

namespace LoopTransformer

namespace UnitSystem

variable {C κ B : Type*} {N : ℕ} (S : UnitSystem C κ B N) {a : C → Fin N}
  {x : C → Option (Fin N)}

/-- The synchronous iteration of the one-rule family `{Φ}` is the iteration of `Φ`. -/
@[blueprint "lem:sync-iter-phi"
  (statement := /-- For the one-rule family $\{\Phi\}$ the synchronous update is
  $\Phi$: $\Gamma^t(E)=\Phi^t(E)$ for every state $E$ and every $t$. -/)]
theorem syncIter_phi (E : Set (C × Fin N)) (t : ℕ) :
    syncIter (fun _ : Unit => S.Phi) E t = S.Phi^[t] E := by
  have h : syncUpdate (fun _ : Unit => S.Phi) = S.Phi := by
    funext E'
    simp [syncUpdate, Set.iUnion_const]
  simp [syncIter, h]

/-- **The number of loops.** The depth of the one-rule family `{Φ}` on a solvable puzzle is
the singles depth or the singles depth plus one. -/
@[blueprint "thm:block-3-depth"
  (statement := /-- For a solvable puzzle of a unit system with finitely many cells, the
  number of loops until $\Phi$ becomes stationary, that is, the depth of the one-rule
  family $\{\Phi\}$, is $D_{\mathrm s}(x)$ or $D_{\mathrm s}(x)+1$. -/)]
theorem depth_phi_eq [Finite C] (ha : S.IsSolution x a) :
    depth (fun _ : Unit => S.Phi) (givens x) = S.singlesDepth x ∨
      depth (fun _ : Unit => S.Phi) (givens x) = S.singlesDepth x + 1 := by
  have hset : {t : ℕ | syncIter (fun _ : Unit => S.Phi) (givens x) (t + 1) =
      syncIter (fun _ : Unit => S.Phi) (givens x) t} =
      {t : ℕ | S.Phi^[t + 1] (givens x) = S.Phi^[t] (givens x)} := by
    ext t
    simp only [syncIter_phi]
  unfold depth
  rw [hset]
  rcases S.isLeast_stable_singlesDepth ha with h | h
  · exact Or.inl h.csInf_eq
  · exact Or.inr h.csInf_eq

/-- **Loops and rule depth.** With `L` the depth of `{Φ}` and `D` the depth of `{𝖤, 𝖧}`:
`L ≤ D ≤ 2 L`. -/
@[blueprint "thm:block-3-depth-rules"
  (statement := /-- Let $L$ be the depth of $\{\Phi\}$ and $D$ the depth of
  $\{\mathsf E,\mathsf H\}$ on a solvable puzzle of a unit system with finitely many
  cells. Then $L\le D\le 2L$. -/)]
theorem depth_phi_le_depth_singlesRules [Finite C] (ha : S.IsSolution x a) :
    depth (fun _ : Unit => S.Phi) (givens x) ≤ depth S.singlesRules (givens x) ∧
      depth S.singlesRules (givens x) ≤ 2 * depth (fun _ : Unit => S.Phi) (givens x) := by
  let T : Set ℕ :=
    {t | S.Phi^[t + 1] (givens x) = S.Phi^[t] (givens x)}
  let D : ℕ := depth S.singlesRules (givens x)
  have hdepth : depth (fun _ : Unit => S.Phi) (givens x) = sInf T := by
    simp only [depth, syncIter_phi, T]
  simp only [hdepth]
  change sInf T ≤ D ∧ D ≤ 2 * sInf T
  have hR : ∀ k, IsRule (trueFacts a) (S.singlesRules k) :=
    S.singlesRules_isRule ha.1
  have hG : givens x ⊆ trueFacts a := S.givens_subset_trueFacts ha
  have hPhi_eq_closure : ∀ t, D ≤ t →
      S.Phi^[t] (givens x) = ruleClosure S.singlesRules (givens x) := by
    intro t ht
    have hΓt : syncIter S.singlesRules (givens x) t =
        ruleClosure S.singlesRules (givens x) :=
      (syncIter_eq_ruleClosure_iff hR hG t).2 ht
    apply Set.Subset.antisymm
    · exact ((S.syncIter_subset_phi_iterate ha t).2).trans
        (syncIter_subset_ruleClosure S.singlesRules (givens x) (2 * t))
    · rw [← hΓt]
      exact (S.syncIter_subset_phi_iterate ha t).1
  have hDmem : D ∈ T := by
    change S.Phi^[D + 1] (givens x) = S.Phi^[D] (givens x)
    rw [hPhi_eq_closure (D + 1) (Nat.le_succ D),
      hPhi_eq_closure D le_rfl]
  have hfirst : sInf T ≤ D := Nat.sInf_le hDmem
  have hSne : T.Nonempty := by
    rcases (S.phi_fixed_point ha).1 with ⟨t, ht⟩
    exact ⟨t, ht⟩
  have hLmem : sInf T ∈ T := Nat.sInf_mem hSne
  change S.Phi^[sInf T + 1] (givens x) =
    S.Phi^[sInf T] (givens x) at hLmem
  have hPhiL : S.Phi^[sInf T] (givens x) =
      ruleClosure S.singlesRules (givens x) :=
    (S.phi_fixed_point ha).2 (sInf T) hLmem
  have hΓ2L : syncIter S.singlesRules (givens x) (2 * sInf T) =
      ruleClosure S.singlesRules (givens x) := by
    apply Set.Subset.antisymm
    · exact syncIter_subset_ruleClosure S.singlesRules (givens x) (2 * sInf T)
    · rw [← hPhiL]
      exact (S.syncIter_subset_phi_iterate ha (sInf T)).2
  have hsecond : D ≤ 2 * sInf T :=
    (syncIter_eq_ruleClosure_iff hR hG (2 * sInf T)).1 hΓ2L
  exact ⟨hfirst, hsecond⟩

end UnitSystem

end LoopTransformer
