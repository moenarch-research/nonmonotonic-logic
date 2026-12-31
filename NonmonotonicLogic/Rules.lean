/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Logic.Relation
public import Mathlib.Tactic.TFAE
public import NonmonotonicLogic.Semantics

/-!
# Rules for nonmonotonic consequence

A consequence relation is a relation `R` between formulas. `R α β` is read "if `α`, then normally
`β`", and is written `α |~ β` in the literature. Kraus, Lehmann and Magidor classify such relations
by the rules under which they are closed.

* `IsCumulative` (system **C**): reflexivity, left logical equivalence, right weakening, cut and
  cautious monotonicity.
* `IsCumulativeLoop` (system **CL**): in addition the rule Loop.
* `IsPreferential` (system **P**): in addition to **C** the rule Or. Loop is then derivable:
  `IsPreferential.isCumulativeLoop`.
* `IsRational` (system **R**): in addition to **P** rational monotonicity.
* `IsCumulative.tfae_monotone`: with full monotonicity a cumulative relation has the easy half of
  the deduction theorem and is transitive, and conversely.

Logical equivalence and entailment in the rules are those of the underlying `Semantics`.

## References

* S. Kraus, D. Lehmann, M. Magidor, *Nonmonotonic reasoning, preferential models and cumulative
  logics*, Artificial Intelligence 44 (1990)
* D. Lehmann, M. Magidor, *What does a conditional knowledge base entail?*, Artificial Intelligence
  55 (1992)
-/

@[expose] public section

namespace NonmonotonicLogic

open Relation

variable {U F : Type*}

/-- System **C**. -/
structure IsCumulative (S : Semantics U F) (R : F → F → Prop) : Prop where
  /-- Reflexivity: `α |~ α`. -/
  refl : ∀ α, R α α
  /-- Left logical equivalence: equivalent premises have the same consequences. -/
  left_equiv : ∀ {α β γ}, S.Entails α β → S.Entails β α → R α γ → R β γ
  /-- Right weakening: what follows classically from a consequence is a consequence. -/
  right_weakening : ∀ {α β γ}, S.Entails α β → R γ α → R γ β
  /-- Cut: from `α ∧ β |~ γ` and `α |~ β` infer `α |~ γ`. -/
  cut : ∀ {α β γ}, R (S.and α β) γ → R α β → R α γ
  /-- Cautious monotonicity: from `α |~ β` and `α |~ γ` infer `α ∧ β |~ γ`. -/
  cautious : ∀ {α β γ}, R α β → R α γ → R (S.and α β) γ

/-- System **CL**. -/
structure IsCumulativeLoop (S : Semantics U F) (R : F → F → Prop) : Prop
    extends IsCumulative S R where
  /-- Loop: from `α₀ |~ α₁`, …, `αₖ₋₁ |~ αₖ` and `αₖ |~ α₀` infer `α₀ |~ αₖ`. -/
  loop : ∀ {α β}, ReflTransGen R α β → R β α → R α β

/-- System **P**. -/
structure IsPreferential (S : Semantics U F) (R : F → F → Prop) : Prop
    extends IsCumulative S R where
  /-- Or: from `α |~ γ` and `β |~ γ` infer `α ∨ β |~ γ`. -/
  or : ∀ {α β γ}, R α γ → R β γ → R (S.or α β) γ

/-- System **R**. -/
structure IsRational (S : Semantics U F) (R : F → F → Prop) : Prop
    extends IsPreferential S R where
  /-- Rational monotonicity: from `α |~ γ` infer `α ∧ β |~ γ`, unless `α |~ ¬β`. -/
  rational : ∀ {α β γ}, R α γ → ¬ R α (S.neg β) → R (S.and α β) γ

variable {S : Semantics U F} {R : F → F → Prop} {α β γ δ : F}

/-! ### System C -/

namespace IsCumulative

variable (h : IsCumulative S R)
include h

/-- Supraclassicality: classical consequences are consequences. -/
theorem of_entails (hαβ : S.Entails α β) : R α β := h.right_weakening hαβ (h.refl α)

/-- The rule And: from `α |~ β` and `α |~ γ` infer `α |~ β ∧ γ`. -/
theorem and (hβ : R α β) (hγ : R α γ) : R α (S.and β γ) := by
  refine h.cut (h.cut (β := γ) (h.of_entails fun w => ?_) (h.cautious hβ hγ)) hβ
  simp only [Semantics.sat_and]
  tauto

/-- Consequences are closed under modus ponens. -/
theorem mp (hβγ : R α (S.imp β γ)) (hβ : R α β) : R α γ :=
  h.right_weakening (fun w hw => by
    rw [Semantics.sat_and, S.sat_imp] at hw
    exact hw.1 hw.2) (h.and hβγ hβ)

/-- If `β` is a consequence of `α` and entails it, then the consequences of `α` are consequences of
`β`. -/
theorem restrict (hαβ : R α β) (hβα : S.Entails β α) (hγ : R α γ) : R β γ :=
  h.left_equiv (fun _ hw => (Semantics.sat_and.mp hw).2)
    (fun w hw => Semantics.sat_and.mpr ⟨hβα w hw, hw⟩) (h.cautious hαβ hγ)

/-- The rule Equivalence: formulas that are consequences of each other have the same
consequences. -/
theorem equivalence (hαβ : R α β) (hβα : R β α) (hγ : R α γ) : R β γ :=
  h.cut (h.left_equiv (fun w hw => by simpa [and_comm] using hw)
    (fun w hw => by simpa [and_comm] using hw) (h.cautious hαβ hγ)) hβα

/-- A formula with an absurd consequence has every consequence. -/
theorem of_bot (hα : R α S.bot) (β : F) : R α β :=
  h.right_weakening (fun w hw => absurd hw (S.not_sat_bot w)) hα

/-- If `α` is absurd, so is every formula of which it is a consequence. -/
theorem bot_of (hβα : R β α) (hα : R α S.bot) : R β S.bot :=
  h.equivalence (h.of_bot hα β) hβα hα

/-- For a cumulative relation the following are equivalent: monotonicity, the easy half of the
deduction theorem, and transitivity. -/
theorem tfae_monotone : List.TFAE [
    ∀ α β γ, S.Entails α β → R β γ → R α γ,
    ∀ α β γ, R α (S.imp β γ) → R (S.and α β) γ,
    ∀ α β γ, R α β → R β γ → R α γ] := by
  tfae_have 1 → 2 := fun hm α β γ hi =>
    h.mp (hm _ _ _ (fun w hw => (Semantics.sat_and.mp hw).1) hi)
      (h.of_entails fun w hw => (Semantics.sat_and.mp hw).2)
  tfae_have 2 → 3 := fun hd α β γ hαβ hβγ => by
    refine h.cut (h.left_equiv (α := S.and β α) (fun w hw => ?_) (fun w hw => ?_)
      (hd _ _ _ (h.right_weakening (fun w hw => ?_) hβγ))) hαβ
    · simpa [and_comm] using hw
    · simpa [and_comm] using hw
    · simp [hw]
  tfae_have 3 → 1 := fun ht α β γ hαβ hβγ => ht _ _ _ (h.of_entails hαβ) hβγ
  tfae_finish

/-- With contraposition a cumulative relation is monotonic. -/
theorem monotone_of_contraposition (hc : ∀ α β, R α β → R (S.neg β) (S.neg α)) :
    ∀ α β γ, S.Entails α β → R β γ → R α γ := by
  intro α β γ hαβ hβγ
  have h1 : R (S.neg γ) (S.neg α) := h.right_weakening (fun w hw => by
    rw [Semantics.sat_neg] at hw ⊢
    exact fun hα => hw (hαβ w hα)) (hc _ _ hβγ)
  exact h.left_equiv (fun w hw => by simpa using hw) (fun w hw => by simpa using hw)
    (h.right_weakening (fun w hw => by simpa using hw) (hc _ _ h1))

end IsCumulative

/-! ### System P -/

namespace IsPreferential

variable (h : IsPreferential S R)
include h

/-- The rule S, the hard half of the deduction theorem, in a slightly more general form: what
follows from `α` follows, on the condition `α`, from every weaker formula. -/
theorem weaken (hαδ : S.Entails α δ) (hγ : R α γ) : R δ (S.imp α γ) := by
  have h1 : R α (S.imp α γ) := h.right_weakening (fun w hw => (S.sat_imp w _ _).mpr fun _ => hw) hγ
  have h2 : R (S.and δ (S.neg α)) (S.imp α γ) := h.of_entails fun w hw => by
    rw [Semantics.sat_and, Semantics.sat_neg] at hw
    exact (S.sat_imp w _ _).mpr fun hα => absurd hα hw.2
  refine h.left_equiv (fun w hw => ?_) (fun w hw => ?_) (h.or h1 h2)
  · rw [Semantics.sat_or, Semantics.sat_and] at hw
    exact hw.elim (hαδ w) And.left
  · rw [Semantics.sat_or, Semantics.sat_and, Semantics.sat_neg]
    tauto

/-- The rule S: from `α ∧ β |~ γ` infer `α |~ β → γ`. -/
theorem imp (hγ : R (S.and α β) γ) : R α (S.imp β γ) :=
  h.mp (β := S.imp (S.and α β) γ) (h.of_entails fun w hw => by simp; tauto)
    (h.weaken (fun w hw => (Semantics.sat_and.mp hw).1) hγ)

/-- Proof by cases: from `α ∧ β |~ γ` and `α ∧ ¬β |~ γ` infer `α |~ γ`. -/
theorem cases (h₁ : R (S.and α β) γ) (h₂ : R (S.and α (S.neg β)) γ) : R α γ := by
  refine h.left_equiv (fun w hw => ?_) (fun w hw => ?_) (h.or h₁ h₂)
  · simp only [Semantics.sat_or, Semantics.sat_and] at hw
    tauto
  · simp only [Semantics.sat_or, Semantics.sat_and, Semantics.sat_neg]
    tauto

/-- If `α ∨ β |~ α` and `β ∨ γ |~ β` then `α ∨ β ∨ γ |~ α`. -/
theorem or_or (h₁ : R (S.or α β) α) (h₂ : R (S.or β γ) β) : R (S.or α (S.or β γ)) α := by
  have h3 : R (S.or α (S.or β γ)) (S.or α β) :=
    h.or (h.of_entails fun w hw => Semantics.sat_or.mpr (.inl hw))
      (h.right_weakening (fun w hw => Semantics.sat_or.mpr (.inr hw)) h₂)
  refine h.cut (h.left_equiv (fun w hw => ?_) (fun w hw => ?_) h₁) h3
  · simp only [Semantics.sat_or, Semantics.sat_and] at hw ⊢
    tauto
  · simp only [Semantics.sat_or, Semantics.sat_and] at hw ⊢
    tauto

/-- The relation `α ∨ β |~ α`, "`α` is at least as normal as `β`", is transitive. -/
theorem or_trans (h₁ : R (S.or α β) α) (h₂ : R (S.or β γ) β) : R (S.or α γ) α :=
  h.restrict (h.right_weakening (fun w hw => Semantics.sat_or.mpr (.inl hw)) (h.or_or h₁ h₂))
    (fun w hw => by simp only [Semantics.sat_or] at hw ⊢; tauto) (h.or_or h₁ h₂)

/-- Every relation that satisfies system **P** satisfies Loop. -/
theorem isCumulativeLoop : IsCumulativeLoop S R where
  toIsCumulative := h.toIsCumulative
  loop {α β} hαβ hβα := by
    have key : R (S.or β α) β := by
      clear hβα
      induction hαβ with
      | refl => exact h.of_entails fun w hw => (Semantics.sat_or.mp hw).elim id id
      | tail _ hbc ih => exact h.or_trans (h.or (h.refl _) hbc) ih
    exact h.restrict (h.or hβα (h.refl α)) (fun w hw => Semantics.sat_or.mpr (.inr hw)) key

end IsPreferential

end NonmonotonicLogic
