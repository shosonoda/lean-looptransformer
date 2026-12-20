import LoopTransformer.Reach.Defs
import LoopTransformer.Chain.Reach
import LoopTransformer.Rules.Order

/-!
# Reach of a sound propagation model (Theorem `thm:reach` (c))

If the model executes the synchronous update `Γ` of a family of rules and the readout
decides a cell only when it has one candidate, then the success time is the depth on the
solvable inputs and infinite otherwise; the statistical solvability is the mass of the
solvable inputs of depth at most `H`; inputs outside the solvable class have no potential,
and inside an explicit potential exists for every rate.

The two statements on potentials hold for every step map that follows the iterates of `Γ`
from the input until the first decided state (`not_hasPotential_of_not_solvable_of_step`,
`propPotential_isPotential_of_step`): a potential constrains the chain before success only,
so the model need not be stopped. The stopped model `propStep` and `Γ` itself are examples.
-/

namespace LoopTransformer

open MeasureTheory
open scoped ENNReal

variable {C D ι : Type*} {ρ : ι → Set (C × D) → Set (C × D)} {E₀ : Set (C × D)} {a : C → D}

/-- A sound state in which every cell has one candidate is the set of true facts; in
particular it is maximal among the sound states. -/
@[blueprint "lem:decided-sound"
  (statement := /-- A sound state in which every cell has one candidate equals
  $\mathcal T_a$; in particular it is maximal among sound states. -/)]
theorem eq_trueFacts_of_decided {E : Set (C × D)} (hE : E ⊆ trueFacts a) (hd : Decided E) :
    E = trueFacts a := by
  refine Set.Subset.antisymm hE ?_
  rintro ⟨c, d⟩ hcd
  obtain ⟨d', hd'⟩ := hd c
  /-- Step 1: the true value $a(c)$ is a candidate of $c$ because $E$ is sound, so it is
  the single candidate of $c$. -/
  have hac : a c ∈ cands E c := fun h => hE h rfl
  rw [hd'] at hac
  /-- Step 2: a value $d\neq a(c)$ is therefore not a candidate of $c$, that is,
  $(c,d)\in E$. -/
  by_contra hmem
  have hdc : d ∈ cands E c := hmem
  rw [hd'] at hdc
  exact hcd ((Set.mem_singleton_iff.mp hac).trans (Set.mem_singleton_iff.mp hdc).symm)

/-! ## The decided iterates -/

/-- If the iterate `Γ^t` of a sound propagation is decided, the iteration is stationary at
`t`: the depth is at most `t`. -/
@[blueprint "lem:depth-le-of-decided-sync-iter"
  (statement := /-- Let the sets of cells and of values be finite, $(\rho_k)_k$ a nonempty
  family of rules for $\mathcal T_a$ and $E_0\subseteq\mathcal T_a$. If $\Gamma^t(E_0)$ is
  decided, then $D(x)\le t$. -/)]
theorem depth_le_of_decided_syncIter [Finite C] [Finite D] [Nonempty ι]
    (hρ : ∀ k, IsRule (trueFacts a) (ρ k)) (hE₀ : E₀ ⊆ trueFacts a) {t : ℕ}
    (hd : Decided (syncIter ρ E₀ t)) : depth ρ E₀ ≤ t := by
  have hT : syncIter ρ E₀ t = trueFacts a :=
    eq_trueFacts_of_decided (syncIter_subset_true hρ hE₀ t) hd
  rw [← syncIter_succ_eq_iff hρ hE₀ t]
  refine Set.Subset.antisymm ?_ (syncIter_mono hρ hE₀ (Nat.le_succ t))
  rw [hT]
  exact syncIter_subset_true hρ hE₀ (t + 1)

/-- On a solvable input the iterate `Γ^t` is decided exactly from the depth on. -/
@[blueprint "lem:decided-sync-iter-iff"
  (statement := /-- Let the sets of cells and of values be finite, $(\rho_k)_k$ a nonempty
  family of rules for $\mathcal T_a$ and $E_0\subseteq\mathcal T_a$. On a solvable input,
  $\Gamma^t(E_0)$ is decided if and only if $D(x)\le t$. -/)]
theorem decided_syncIter_iff [Finite C] [Finite D] [Nonempty ι]
    (hρ : ∀ k, IsRule (trueFacts a) (ρ k)) (hE₀ : E₀ ⊆ trueFacts a) (hs : Solvable ρ E₀)
    (t : ℕ) : Decided (syncIter ρ E₀ t) ↔ depth ρ E₀ ≤ t := by
  refine ⟨depth_le_of_decided_syncIter hρ hE₀, fun ht => ?_⟩
  rw [(syncIter_eq_ruleClosure_iff hρ hE₀ t).mpr ht]
  exact hs

/-- Outside the solvable class no iterate of the synchronous update is decided. -/
@[blueprint "lem:not-decided-sync-iter"
  (statement := /-- Let every $\rho_k$ be a rule for $\mathcal T_a$ and
  $E_0\subseteq\mathcal T_a$. If the input is not solvable, then no $\Gamma^t(E_0)$
  is decided. -/)]
theorem not_decided_syncIter (hρ : ∀ k, IsRule (trueFacts a) (ρ k)) (hE₀ : E₀ ⊆ trueFacts a)
    (hs : ¬ Solvable ρ E₀) (t : ℕ) : ¬ Decided (syncIter ρ E₀ t) := by
  intro hd
  have hT : syncIter ρ E₀ t = trueFacts a :=
    eq_trueFacts_of_decided (syncIter_subset_true hρ hE₀ t) hd
  have hcl : ruleClosure ρ E₀ = syncIter ρ E₀ t :=
    Set.Subset.antisymm (hT ▸ ruleClosure_subset_true hρ hE₀)
      (syncIter_subset_ruleClosure ρ E₀ t)
  refine hs ?_
  unfold Solvable
  rw [hcl]
  exact hd

/-! ## The success time -/

/-- **Theorem `thm:reach` (c), success time on solvable inputs.** `T_x = D(x)`. -/
@[blueprint "thm:reach-c-solvable"
  (statement := /-- Suppose that $F$ executes the synchronous update $\Gamma$ of a family
  $\mathcal R$ and the readout decides a cell only when it has one candidate. Then
  $T_x=D(x)$ for $x\in\mathcal C_{\mathcal R}$. -/)]
theorem propTime_eq_depth [Finite C] [Finite D] [Nonempty ι]
    (hρ : ∀ k, IsRule (trueFacts a) (ρ k)) (hE₀ : E₀ ⊆ trueFacts a) (hs : Solvable ρ E₀) :
    propTime ρ E₀ = depth ρ E₀ := by
  unfold propTime
  refine le_antisymm ?_ ?_
  · /-- Step 1: $\Gamma^{D}=\Gamma^\infty$ is decided because the input is solvable, so
    $T_x\le D(x)$. -/
    exact iInf₂_le (depth ρ E₀) ((decided_syncIter_iff hρ hE₀ hs _).mpr le_rfl)
  · /-- Step 2: a decided sound state is $\mathcal T_a$, the largest sound state, so the
    iteration is stationary from the first decided $\Gamma^t$ on: $D(x)\le T_x$. -/
    exact le_iInf₂ fun t ht => Nat.cast_le.mpr (depth_le_of_decided_syncIter hρ hE₀ ht)

/-- **Theorem `thm:reach` (c), success time on the other inputs.** `T_x = ∞`. -/
@[blueprint "thm:reach-c-unsolvable"
  (statement := /-- In the same setting, $T_x=\infty$ for
  $x\notin\mathcal C_{\mathcal R}$. -/)]
theorem propTime_eq_top (hρ : ∀ k, IsRule (trueFacts a) (ρ k)) (hE₀ : E₀ ⊆ trueFacts a)
    (hs : ¬ Solvable ρ E₀) : propTime ρ E₀ = ⊤ := by
  unfold propTime
  /-- Step 1: a decided $\Gamma^t$ would be $\mathcal T_a$; then $\Gamma^\infty$, which
  lies between $\Gamma^t$ and $\mathcal T_a$, would be decided. So no $\Gamma^t$ is
  decided and the infimum is over the empty set. -/
  exact iInf_eq_top.mpr fun t => iInf_eq_top.mpr fun ht =>
    absurd ht (not_decided_syncIter hρ hE₀ hs t)

/-- **Theorem `thm:reach` (c), statistical solvability.**
`SS_H(μ) = μ(𝒞_ℛ ∩ {D ≤ H})` and `SS_∞(μ) = μ(𝒞_ℛ)`. -/
@[blueprint "thm:reach-c-ss"
  (statement := /-- So $\mathrm{SS}_H(\mu)=\mu\bigl(\mathcal C_{\mathcal R}\cap\{D\le H\}
  \bigr)$ and $\mathrm{SS}_\infty(\mu)=\mu(\mathcal C_{\mathcal R})$. -/)]
theorem solvability_eq [Finite C] [Finite D] [Nonempty ι] {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (ρ : X → ι → Set (C × D) → Set (C × D)) (E₀ : X → Set (C × D))
    (a : X → C → D) (hρ : ∀ x k, IsRule (trueFacts (a x)) (ρ x k))
    (hE₀ : ∀ x, E₀ x ⊆ trueFacts (a x)) :
    (∀ H : ℕ, μ {x | propTime (ρ x) (E₀ x) ≤ H}
        = μ ({x | Solvable (ρ x) (E₀ x)} ∩ {x | depth (ρ x) (E₀ x) ≤ H})) ∧
      μ {x | propTime (ρ x) (E₀ x) < ⊤} = μ {x | Solvable (ρ x) (E₀ x)} := by
  /-- Step 1: pointwise, $T_x\le H$ if and only if $x$ is solvable and $D(x)\le H$. -/
  have h1 : ∀ x (H : ℕ), propTime (ρ x) (E₀ x) ≤ H ↔
      Solvable (ρ x) (E₀ x) ∧ depth (ρ x) (E₀ x) ≤ H := by
    intro x H
    by_cases hs : Solvable (ρ x) (E₀ x)
    · rw [propTime_eq_depth (hρ x) (hE₀ x) hs, Nat.cast_le]
      simp [hs]
    · rw [propTime_eq_top (hρ x) (hE₀ x) hs]
      simp [hs]
  /-- Step 2: pointwise, $T_x<\infty$ if and only if $x$ is solvable. -/
  have h2 : ∀ x, propTime (ρ x) (E₀ x) < ⊤ ↔ Solvable (ρ x) (E₀ x) := by
    intro x
    by_cases hs : Solvable (ρ x) (E₀ x)
    · rw [propTime_eq_depth (hρ x) (hE₀ x) hs]
      simp [hs]
    · rw [propTime_eq_top (hρ x) (hE₀ x) hs]
      simp [hs]
  /-- Step 3: the sets are equal, hence so are their measures. -/
  refine ⟨fun H => ?_, ?_⟩
  · congr 1
    ext x
    exact h1 x H
  · congr 1
    ext x
    exact h2 x

/-! ## Potentials -/

/-- The integral of a function against a point mass is its value at the point. -/
@[blueprint "lem:tsum-pure-mul"
  (statement := /-- For a point $s$ and a function $V$ with values in $[0,\infty]$,
  $\sum_{s'}\delta_s(s')\,V(s')=V(s)$, where $\delta_s$ is the point mass at $s$. -/)]
theorem tsum_pure_mul {S : Type*} (s : S) (V : S → ℝ≥0∞) :
    ∑' s', PMF.pure s s' * V s' = V s := by
  rw [tsum_eq_single s]
  · simp
  · intro s' hs'
    simp [PMF.pure_apply, hs']

/-- The stopped propagation model keeps a decided state. -/
@[blueprint "lem:prop-step-of-decided"
  (statement := /-- One loop of the stopped propagation model maps a decided state $E$
  to $E$. -/)]
theorem propStep_of_decided {E : Set (C × D)} (h : Decided E) : propStep ρ E = E :=
  ite_eq_left h

/-- The stopped propagation model applies the synchronous update to a state that is not
decided. -/
@[blueprint "lem:prop-step-of-not-decided"
  (statement := /-- One loop of the stopped propagation model maps a state $E$ that is
  not decided to $\Gamma(E)$. -/)]
theorem propStep_of_not_decided {E : Set (C × D)} (h : ¬ Decided E) :
    propStep ρ E = syncUpdate ρ E :=
  ite_eq_right h

/-- **Theorem `thm:reach` (c), no potential outside the solvable class, for a step map
that follows the synchronous update.** The step map `F` only has to send `Γ^t(E₀)` to
`Γ^{t+1}(E₀)` as long as `Γ^t(E₀)` is not decided; the stopped model and `Γ` itself do. -/
@[blueprint "thm:reach-c-no-potential-step"
  (statement := /-- Let every $\rho_k$ be a rule for $\mathcal T_a$,
  $E_0\subseteq\mathcal T_a$, and let $F$ be a step map that follows the synchronous update
  from $E_0$ until the first decided state: $F(\Gamma^t(E_0))=\Gamma^{t+1}(E_0)$ whenever
  $\Gamma^t(E_0)$ is not decided (for example the stopped propagation model, or $\Gamma$
  itself). If the input is outside $\mathcal C_{\mathcal R}$, the deterministic chain
  $E\mapsto F(E)$ started at $E_0$ has no potential. -/)]
theorem not_hasPotential_of_not_solvable_of_step {F : Set (C × D) → Set (C × D)}
    (hF : ∀ t, ¬ Decided (syncIter ρ E₀ t) → F (syncIter ρ E₀ t) = syncIter ρ E₀ (t + 1))
    (hρ : ∀ k, IsRule (trueFacts a) (ρ k)) (hE₀ : E₀ ⊆ trueFacts a) (hs : ¬ Solvable ρ E₀) :
    ¬ HasPotential (fun E => PMF.pure (F E)) {E | Decided E} (PMF.pure E₀) := by
  rintro ⟨r, hr, V, hV⟩
  /-- Step 1: $V(E_0)<\infty$, by the integrability against the point mass at $E_0$. -/
  have h0 : V E₀ ≠ ∞ := by
    have h : ∑' E, PMF.pure E₀ E * V E ≠ ∞ := hV.integrable
    rwa [tsum_pure_mul] at h
  /-- Step 2: no $\Gamma^t$ is decided, so the chain moves from $\Gamma^t$ to
  $\Gamma^{t+1}$, and the drift inequality at the state $\Gamma^t$, which is outside the
  success set, reads $V(\Gamma^{t+1})\le r\,V(\Gamma^t)$. -/
  have hstep : ∀ t, V (syncIter ρ E₀ (t + 1)) ≤ r * V (syncIter ρ E₀ t) := by
    intro t
    have hnd : ¬ Decided (syncIter ρ E₀ t) := not_decided_syncIter hρ hE₀ hs t
    have h : ∑' E, PMF.pure (F (syncIter ρ E₀ t)) E * V E
        ≤ r * V (syncIter ρ E₀ t) := hV.drift _ hnd
    rwa [tsum_pure_mul, hF t hnd] at h
  /-- Step 3: by induction $V(\Gamma^t)\le r^t\,V(E_0)$, and $V(\Gamma^t)\ge1$ because
  $\Gamma^t$ is not decided. -/
  have hpow : ∀ t, V (syncIter ρ E₀ t) ≤ r ^ t * V E₀ := by
    intro t
    induction t with
    | zero => simp [syncIter_zero]
    | succ t ih =>
      calc V (syncIter ρ E₀ (t + 1)) ≤ r * V (syncIter ρ E₀ t) := hstep t
        _ ≤ r * (r ^ t * V E₀) := by gcongr
        _ = r ^ (t + 1) * V E₀ := by rw [pow_succ', mul_assoc]
  have hone : ∀ t, 1 ≤ r ^ t * V E₀ := fun t =>
    (hV.one_le _ (not_decided_syncIter hρ hE₀ hs t)).trans (hpow t)
  /-- Step 4: $r^t\,V(E_0)\to0$ because $r<1$ and $V(E_0)<\infty$, which contradicts
  $1\le r^t\,V(E_0)$. -/
  have hlim : Filter.Tendsto (fun t : ℕ => r ^ t * V E₀) Filter.atTop (nhds 0) := by
    have h := ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr) (Or.inr h0)
    simpa using h
  obtain ⟨t, ht⟩ := (hlim.eventually_lt_const zero_lt_one).exists
  exact absurd (hone t) (not_le.mpr ht)

/-- **Theorem `thm:reach` (c), no potential outside the solvable class.** -/
@[blueprint "thm:reach-c-no-potential"
  (statement := /-- Inputs outside $\mathcal C_{\mathcal R}$ have no potential. -/)]
theorem not_hasPotential_of_not_solvable
    (hρ : ∀ k, IsRule (trueFacts a) (ρ k)) (hE₀ : E₀ ⊆ trueFacts a) (hs : ¬ Solvable ρ E₀) :
    ¬ HasPotential (fun E => PMF.pure (propStep ρ E)) {E | Decided E} (PMF.pure E₀) := by
  /-- Step 1: the stopped propagation model sends a state $\Gamma^t(E_0)$ that is not
  decided to $\Gamma^{t+1}(E_0)$, so Theorem~\ref{thm:reach-c-no-potential-step} applies:
  no $\Gamma^t$ is decided, the drift inequality gives $1\le V(\Gamma^t)\le r^tV(E_0)$ for
  all $t$, and $r^tV(E_0)\to0$. -/
  exact not_hasPotential_of_not_solvable_of_step
    (fun t ht => (propStep_of_not_decided ht).trans (syncIter_succ ρ E₀ t).symm) hρ hE₀ hs

/-- On a solvable input the potential at `Γ^t`, `t ≤ D`, is at most `r^{-(D - t)}`. -/
@[blueprint "lem:prop-potential-sync-iter-le"
  (statement := /-- Let the sets of cells and of values be finite, $(\rho_k)_k$ a nonempty
  family of rules for $\mathcal T_a$ and $E_0\subseteq\mathcal T_a$. On a solvable input,
  $V_x(\Gamma^t(E_0))\le(\rho^{-1})^{D(x)-t}$ for every $t\le D(x)$ and every
  $\rho\in[0,\infty]$, where $V_x$ is the potential of rate $\rho$. -/)]
theorem propPotential_syncIter_le [Finite C] [Finite D] [Nonempty ι]
    (hρ : ∀ k, IsRule (trueFacts a) (ρ k)) (hE₀ : E₀ ⊆ trueFacts a) (hs : Solvable ρ E₀)
    (r : ℝ≥0∞) {t : ℕ} (ht : t ≤ depth ρ E₀) :
    propPotential ρ E₀ r (syncIter ρ E₀ t) ≤ r⁻¹ ^ (depth ρ E₀ - t) := by
  unfold propPotential
  split_ifs with hd
  · exact zero_le
  · have hlt : t < depth ρ E₀ :=
      lt_of_le_of_ne ht fun h => hd ((decided_syncIter_iff hρ hE₀ hs t).mpr h.ge)
    exact iInf₂_le t ⟨hlt, rfl⟩

/-- **Theorem `thm:reach` (c), the potential inside the solvable class, for a step map that
follows the synchronous update.** The step map `F` only has to send `Γ^t(E₀)` to
`Γ^{t+1}(E₀)` as long as `Γ^t(E₀)` is not decided; the stopped model and `Γ` itself do. For
every rate `0 < r < 1`, `V(Γ^t) = r^{-(D - t)}` for `t < D` and `V = 0` on the decided states
define a potential. -/
@[blueprint "thm:reach-c-potential-step"
  (statement := /-- Let the sets of cells and of values be finite, $(\rho_k)_k$ a nonempty
  family of rules for $\mathcal T_a$, $E_0\subseteq\mathcal T_a$, and let $F$ be a step map
  that follows the synchronous update from $E_0$ until the first decided state:
  $F(\Gamma^t(E_0))=\Gamma^{t+1}(E_0)$ whenever $\Gamma^t(E_0)$ is not decided (for example
  the stopped propagation model, or $\Gamma$ itself). On a solvable input,
  $V_x(\Gamma^t)=\rho^{-(D(x)-t)}$ for $t<D(x)$ and $V_x=0$ on the decided states define a
  potential of the deterministic chain $E\mapsto F(E)$ started at $E_0$, for every rate
  $0<\rho<1$. -/)]
theorem propPotential_isPotential_of_step [Finite C] [Finite D] [Nonempty ι]
    {F : Set (C × D) → Set (C × D)}
    (hF : ∀ t, ¬ Decided (syncIter ρ E₀ t) → F (syncIter ρ E₀ t) = syncIter ρ E₀ (t + 1))
    (hρ : ∀ k, IsRule (trueFacts a) (ρ k)) (hE₀ : E₀ ⊆ trueFacts a) (hs : Solvable ρ E₀)
    {r : ℝ≥0∞} (hr0 : 0 < r) (hr1 : r < 1) :
    IsPotential (fun E => PMF.pure (F E)) {E | Decided E} (PMF.pure E₀) r
      (propPotential ρ E₀ r) := by
  have hr0' : r ≠ 0 := hr0.ne'
  have hrt : r ≠ ∞ := (hr1.trans ENNReal.one_lt_top).ne
  have hinv : 1 ≤ r⁻¹ := ENNReal.one_le_inv.mpr hr1.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · /-- Step 1: $V=0$ on the decided states, by definition. -/
    intro E hE
    have hE' : Decided E := hE
    rw [propPotential, ite_eq_left hE']
  · /-- Step 2: $V\ge1$ on the other states: every term $r^{-(D-t)}$ of the infimum is at
    least $1$ (and the empty infimum is $\infty$). -/
    intro E hE
    have hE' : ¬ Decided E := hE
    rw [propPotential, ite_eq_right hE']
    exact le_iInf₂ fun t _ => one_le_pow_of_one_le' hinv _
  · /-- Step 3: the drift inequality $V(F(E))\le r\,V(E)$ at a state $E$ that is not
    decided. It is enough to bound $V(F(E))/r$ by each term of the infimum: if
    $E=\Gamma^t$ with $t<D$, then $F(E)=\Gamma^{t+1}$ and
    $V(\Gamma^{t+1})\le r^{-(D-t-1)}=r\cdot r^{-(D-t)}$, where $V(\Gamma^{D})=0$ because
    $\Gamma^{D}=\Gamma^\infty$ is decided. If $E$ is not on the trajectory, $V(E)=\infty$. -/
    intro E hE
    have hE' : ¬ Decided E := hE
    change ∑' E', PMF.pure (F E) E' * propPotential ρ E₀ r E' ≤ r * propPotential ρ E₀ r E
    rw [tsum_pure_mul, mul_comm r, ← ENNReal.div_le_iff_le_mul (Or.inl hr0') (Or.inl hrt)]
    conv_rhs => rw [propPotential, ite_eq_right hE']
    refine le_iInf₂ fun t ht => ?_
    obtain ⟨ht, rfl⟩ := ht
    rw [hF t hE', ENNReal.div_le_iff_le_mul (Or.inl hr0') (Or.inl hrt)]
    calc propPotential ρ E₀ r (syncIter ρ E₀ (t + 1))
        ≤ r⁻¹ ^ (depth ρ E₀ - (t + 1)) := propPotential_syncIter_le hρ hE₀ hs r ht
      _ = r⁻¹ ^ (depth ρ E₀ - t) * r := by
        have hsub : depth ρ E₀ - t = depth ρ E₀ - (t + 1) + 1 := by omega
        rw [hsub, pow_succ, mul_assoc, ENNReal.inv_mul_cancel hr0' hrt, mul_one]
  · /-- Step 4: $\nu V=V(E_0)=V(\Gamma^0)\le r^{-D}<\infty$. -/
    change ∑' E, PMF.pure E₀ E * propPotential ρ E₀ r E ≠ ∞
    rw [tsum_pure_mul]
    refine ne_top_of_le_ne_top ?_ (propPotential_syncIter_le hρ hE₀ hs r (Nat.zero_le _))
    exact ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hr0')

/-- **Theorem `thm:reach` (c), the potential inside the solvable class.** For every rate
`0 < r < 1`, `V(Γ^t) = r^{-(D - t)}` for `t < D` and `V = 0` on the decided states define a
potential. -/
@[blueprint "thm:reach-c-potential"
  (statement := /-- Inside $\mathcal C_{\mathcal R}$, $V_x(\Gamma^t)=\rho^{-(D(x)-t)}$ for
  $t<D(x)$ and $V_x(\Gamma^\infty)=0$ define a potential for every rate $0<\rho<1$. -/)]
theorem propPotential_isPotential [Finite C] [Finite D] [Nonempty ι]
    (hρ : ∀ k, IsRule (trueFacts a) (ρ k)) (hE₀ : E₀ ⊆ trueFacts a) (hs : Solvable ρ E₀)
    {r : ℝ≥0∞} (hr0 : 0 < r) (hr1 : r < 1) :
    IsPotential (fun E => PMF.pure (propStep ρ E)) {E | Decided E} (PMF.pure E₀) r
      (propPotential ρ E₀ r) := by
  /-- Step 1: the stopped propagation model sends a state $\Gamma^t(E_0)$ that is not
  decided to $\Gamma^{t+1}(E_0)$, so Theorem~\ref{thm:reach-c-potential-step} applies:
  $V=0$ on the decided states, $V\ge1$ elsewhere, $V(\Gamma^{t+1})\le r\,V(\Gamma^t)$ for
  $t<D$, and $\nu V=V(E_0)\le r^{-D}<\infty$. -/
  exact propPotential_isPotential_of_step
    (fun t ht => (propStep_of_not_decided ht).trans (syncIter_succ ρ E₀ t).symm) hρ hE₀ hs
    hr0 hr1

end LoopTransformer
