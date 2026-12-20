import LoopTransformer.Rules.Defs
import LoopTransformer.Chain.Defs

/-!
# The propagation model as a chain

Definition module for Theorem `thm:reach` (c): the model that executes the synchronous
update `Γ` of a family of rules, with a readout that decides a cell only when it has one
candidate, seen as a (deterministic) chain on the set of states with the decided states as
absorbing success set.
-/

namespace LoopTransformer

open scoped ENNReal

variable {C D ι : Type*}

/-- One loop of the stopped propagation model: a decided state is kept, otherwise the
synchronous update is applied. -/
@[blueprint "def:prop-step"
  (statement := /-- One loop of the stopped propagation model keeps a decided state and
  applies the synchronous update $\Gamma$ otherwise. -/)]
noncomputable def propStep (ρ : ι → Set (C × D) → Set (C × D)) (E : Set (C × D)) :
    Set (C × D) :=
  open Classical in if Decided E then E else syncUpdate ρ E

/-- The potential of Theorem `thm:reach` (c): `V(Γ^t) = r^{-(D - t)}` for `t < D` (the
depth), `V = 0` on the decided states, and `V = ∞` on the other states (which the model
does not reach). -/
@[blueprint "def:prop-potential"
  (statement := /-- $V_x(\Gamma^t)=\rho^{-(D(x)-t)}$ for $t<D(x)$ and $V_x=0$ on the
  decided states (in particular $V_x(\Gamma^\infty)=0$ on a solvable input); on the states
  that the model does not visit, $V_x=\infty$. -/)]
noncomputable def propPotential (ρ : ι → Set (C × D) → Set (C × D)) (E₀ : Set (C × D))
    (r : ℝ≥0∞) (E : Set (C × D)) : ℝ≥0∞ :=
  open Classical in
  if Decided E then 0
  else ⨅ (t : ℕ) (_ : t < depth ρ E₀ ∧ E = syncIter ρ E₀ t), r⁻¹ ^ (depth ρ E₀ - t)

end LoopTransformer
