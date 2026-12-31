/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Data.Fintype.Pi
public import NonmonotonicLogic.Models

/-!
# The systems are different

System **C** is weaker than **CL**, **CL** is weaker than **P**, **P** is weaker than **R**, and
**R** is weaker than monotonic consequence. Each of the four theorems gives a small model whose
consequence relation satisfies the weaker system and not the stronger one. The formulas are the sets
of worlds.

The countermodels are our own. Kraus, Lehmann and Magidor, and Lehmann and Magidor for the third
theorem, give models with the same purpose.

## References

* S. Kraus, D. Lehmann, M. Magidor, *Nonmonotonic reasoning, preferential models and cumulative
  logics*, Artificial Intelligence 44 (1990)
* D. Lehmann, M. Magidor, *What does a conditional knowledge base entail?*, Artificial Intelligence
  55 (1992)
-/

@[expose] public section

namespace NonmonotonicLogic

open Relation Semantics

/-- The worlds that are possible in a state of `loopModel`. -/
def loopLabel (s : Fin 4) : Finset (Fin 3) := {w | s = 3 ∨ s.val = w.val}

/-- The preference between the states of `loopModel`. -/
def loopPrec (s t : Fin 4) : Bool := t ≠ 3 ∧ (s = 3 ∨ s.val = (t.val + 1) % 3)

/-- A cumulative model without Loop. The states `0`, `1`, `2` are preferred to each other in a
circle, and `3` is preferred to all of them. In `3` all worlds are possible, so that only what is
true everywhere holds there. -/
def loopModel : CumulativeModel (finsets (Fin 3)) where
  State := Fin 4
  label s := loopLabel s
  label_nonempty := by
    change ∀ s : Fin 4, ∃ w : Fin 3, w ∈ loopLabel s
    decide
  prec s t := loopPrec s t
  smooth := by
    have key : ∀ (α : Finset (Fin 3)) (s : Fin 4), loopLabel s ⊆ α →
        (loopLabel s ⊆ α ∧ ∀ t, loopLabel t ⊆ α → ¬ loopPrec t s) ∨
        ∃ t, (loopLabel t ⊆ α ∧ ∀ r, loopLabel r ⊆ α → ¬ loopPrec r t) ∧ loopPrec t s := by
      decide +kernel
    exact key

/-- System **C** does not give the rule Loop. -/
theorem exists_isCumulative_not_loop : ∃ R : Finset (Fin 3) → Finset (Fin 3) → Prop,
    IsCumulative (finsets (Fin 3)) R ∧ ¬ IsCumulativeLoop (finsets (Fin 3)) R := by
  refine ⟨loopModel.Cons, loopModel.isCumulative, fun h => ?_⟩
  have key : ∀ α β : Finset (Fin 3), loopModel.Cons α β ↔
      ∀ s : Fin 4, (loopLabel s ⊆ α ∧ ∀ t : Fin 4, loopLabel t ⊆ α → ¬ loopPrec t s) →
        loopLabel s ⊆ β := fun _ _ => Iff.rfl
  have h01 : loopModel.Cons {0, 1} {1, 2} := (key _ _).mpr (by decide +kernel)
  have h12 : loopModel.Cons {1, 2} {2, 0} := (key _ _).mpr (by decide +kernel)
  have h20 : loopModel.Cons {2, 0} {0, 1} := (key _ _).mpr (by decide +kernel)
  exact absurd ((key _ _).mp (h.loop ((ReflTransGen.single h01).tail h12) h20)) (by decide +kernel)

/-- An ordered cumulative model without Or. Neither of its two states is preferred to the other. In
the first the world `2` is possible, in the second the worlds `0` and `1`. -/
def orModel : CumulativeModel (finsets (Fin 3)) where
  State := Bool
  label s := {w | s = true ↔ w = 2}
  label_nonempty := by
    change ∀ s : Bool, ∃ w : Fin 3, s = true ↔ w = 2
    decide
  prec _ _ := False
  smooth _ _ hs := .inl ⟨hs, fun _ _ => id⟩

/-- The preference of `orModel` is a strict partial order. -/
theorem orModel_isOrdered : orModel.IsOrdered := ⟨fun _ => id, fun h _ => h⟩

/-- System **CL** does not give the rule Or. -/
theorem exists_isCumulativeLoop_not_or : ∃ R : Finset (Fin 3) → Finset (Fin 3) → Prop,
    IsCumulativeLoop (finsets (Fin 3)) R ∧ ¬ IsPreferential (finsets (Fin 3)) R := by
  refine ⟨orModel.Cons, orModel_isOrdered.isCumulativeLoop, fun h => ?_⟩
  have key : ∀ α β : Finset (Fin 3), orModel.Cons α β ↔
      ∀ s : Bool, (∀ w : Fin 3, (s = true ↔ w = 2) → w ∈ α) →
        ∀ w : Fin 3, (s = true ↔ w = 2) → w ∈ β :=
    fun _ _ => forall_congr' fun _ => ⟨fun h hs => h ⟨hs, fun _ _ => id⟩, fun h hs => h hs.1⟩
  have h0 : orModel.Cons {0, 2} {2} := (key _ _).mpr (by decide +kernel)
  have h1 : orModel.Cons {1, 2} {2} := (key _ _).mpr (by decide +kernel)
  exact absurd ((key _ _).mp (h.or h0 h1)) (by decide +kernel)

/-- The preferential model on a finite set of worlds with a given order. -/
def finiteModel {U : Type} [Fintype U] [DecidableEq U] (prec : U → U → Prop)
    (irrefl : ∀ s, ¬ prec s s) (trans : ∀ {r s t}, prec r s → prec s t → prec r t) :
    PreferentialModel (finsets U) where
  State := U
  label := id
  prec := prec
  irrefl := irrefl
  trans := trans
  smooth _ := by
    have : IsStrictOrder U prec := { irrefl := irrefl, trans := fun _ _ _ => trans }
    exact smooth_of_wellFounded (Finite.wellFounded_of_trans_of_irrefl prec) trans _

/-- System **P** does not give rational monotonicity. In the countermodel the world `0` is preferred
to `1`, and `2` is not comparable with them. -/
theorem exists_isPreferential_not_rational : ∃ R : Finset (Fin 3) → Finset (Fin 3) → Prop,
    IsPreferential (finsets (Fin 3)) R ∧ ¬ IsRational (finsets (Fin 3)) R := by
  let M := finiteModel (U := Fin 3) (fun s t => s = 0 ∧ t = 1) (by decide)
    (fun h₁ h₂ => absurd (h₁.2.symm.trans h₂.1) (by decide))
  refine ⟨M.Cons, M.isPreferential, fun h => ?_⟩
  have key : ∀ α β : Finset (Fin 3), M.Cons α β ↔
      ∀ s : Fin 3, (s ∈ α ∧ ∀ t ∈ α, ¬ (t = 0 ∧ s = 1)) → s ∈ β := fun _ _ => Iff.rfl
  have h1 : M.Cons Finset.univ {0, 2} := (key _ _).mpr (by decide +kernel)
  have h2 : ¬ M.Cons Finset.univ ((finsets (Fin 3)).neg {1, 2}) :=
    (key _ _).not.mpr (by decide +kernel)
  exact absurd ((key _ _).mp (h.rational h1 h2)) (by decide +kernel)

/-- System **R** does not give monotonicity. In the countermodel the world `false` is preferred to
`true`. -/
theorem exists_isRational_not_monotone : ∃ R : Finset Bool → Finset Bool → Prop,
    IsRational (finsets Bool) R ∧
      ¬ ∀ α β γ, (finsets Bool).Entails α β → R β γ → R α γ := by
  let M := finiteModel (U := Bool) (· < ·) (by decide) lt_trans
  have hlt : ∀ r s t : Bool, r < t → r < s ∨ s < t := by decide
  have hM : M.IsRanked := fun {r s t} => hlt r s t
  refine ⟨M.Cons, hM.isRational, fun h => ?_⟩
  have key : ∀ α β : Finset Bool, M.Cons α β ↔
      ∀ s : Bool, (s ∈ α ∧ ∀ t ∈ α, ¬ t < s) → s ∈ β := fun _ _ => Iff.rfl
  exact absurd ((key _ _).mp (h {true} Finset.univ {false} (fun w _ => Finset.mem_univ w)
    ((key _ _).mpr (by decide)))) (by decide)

end NonmonotonicLogic
