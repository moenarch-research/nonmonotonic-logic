/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Closure
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Constructions

/-!
# The underlying classical logic

Kraus, Lehmann and Magidor start from a language that is closed under the classical connectives, a
set `U` of worlds, and a relation of satisfaction between worlds and formulas that treats the
connectives classically. `Semantics U F` is that notion. The primitive connectives are `⊥` and `→`,
and the others are defined from them. Consequence is truth preservation over the worlds in `U`. By
the choice of `U` some formulas can be made true from the start, such as "penguins are birds".

They also assume compactness: a set of formulas has a model if each of its finite subsets has one.
Here this is a separate hypothesis, `Semantics.Compact`, because only some results need it.

* `Semantics.Cn`: the consequences of a set of formulas, as a closure operator.
* `Formula.classical`: classical propositional logic. It is compact.
* `Semantics.finsets`: the finite sets of worlds as formulas, for small countermodels.

## References

* S. Kraus, D. Lehmann, M. Magidor, *Nonmonotonic reasoning, preferential models and cumulative
  logics*, Artificial Intelligence 44 (1990)
-/

@[expose] public section

namespace NonmonotonicLogic

variable {U F : Type*}

/-- Worlds, formulas with `⊥` and `→`, and a relation of satisfaction that is classical on them. -/
structure Semantics (U F : Type*) where
  /-- The formula is true in the world. -/
  sat : U → F → Prop
  /-- Falsity. -/
  bot : F
  /-- Material implication. -/
  imp : F → F → F
  /-- Falsity is true nowhere. -/
  not_sat_bot : ∀ w, ¬ sat w bot
  /-- An implication is true if its premise is false or its conclusion is true. -/
  sat_imp : ∀ w α β, sat w (imp α β) ↔ (sat w α → sat w β)

namespace Semantics

variable (S : Semantics U F) {α β γ : F} {w : U} {X Y : Set F}

/-- Negation, `α → ⊥`. -/
def neg (α : F) : F := S.imp α S.bot

/-- Conjunction, `¬(α → ¬β)`. -/
def and (α β : F) : F := S.neg (S.imp α (S.neg β))

/-- Disjunction, `¬α → β`. -/
def or (α β : F) : F := S.imp (S.neg α) β

/-- Truth, `¬⊥`. -/
def top : F := S.neg S.bot

variable {S}

attribute [simp] not_sat_bot sat_imp

@[simp] theorem sat_neg : S.sat w (S.neg α) ↔ ¬ S.sat w α := by simp [neg]

@[simp] theorem sat_and : S.sat w (S.and α β) ↔ S.sat w α ∧ S.sat w β := by simp [and]

@[simp] theorem sat_or : S.sat w (S.or α β) ↔ S.sat w α ∨ S.sat w β := by
  simp [or, or_iff_not_imp_left]

@[simp] theorem sat_top : S.sat w S.top := by simp [top]

variable (S) in
/-- `β` is true in every world in which `α` is true. -/
def Entails (α β : F) : Prop := ∀ w, S.sat w α → S.sat w β

variable (S) in
/-- The worlds in which every formula of `X` is true. -/
def modelsOf (X : Set F) : Set U := {w | ∀ φ ∈ X, S.sat w φ}

variable (S) in
/-- The formulas that are true in every world of `V`. -/
def theoryOf (V : Set U) : Set F := {φ | ∀ w ∈ V, S.sat w φ}

theorem mem_modelsOf : w ∈ S.modelsOf X ↔ ∀ φ ∈ X, S.sat w φ := Iff.rfl

theorem mem_theoryOf {V : Set U} : α ∈ S.theoryOf V ↔ ∀ w ∈ V, S.sat w α := Iff.rfl

/-- More formulas have fewer models. -/
theorem modelsOf_anti (h : X ⊆ Y) : S.modelsOf Y ⊆ S.modelsOf X := fun _ hw φ hφ => hw φ (h hφ)

/-- Fewer formulas are true in all worlds of a larger set. -/
theorem theoryOf_anti {V W : Set U} (h : V ⊆ W) : S.theoryOf W ⊆ S.theoryOf V :=
  fun _ hφ w hw => hφ w (h hw)

variable (S) in
/-- The consequences of `X`: what is true in every world in which all of `X` is true. -/
def Cn : ClosureOperator (Set F) :=
  .mk₂ (fun X => S.theoryOf (S.modelsOf X)) (fun _ _ h _ hw => hw _ h)
    fun _ _ h _ hφ w hw => hφ w fun _ hψ => h hψ w hw

/-- A formula is a consequence of `X` iff it is true in every world in which all of `X` is true. -/
theorem mem_Cn : α ∈ S.Cn X ↔ ∀ w, (∀ φ ∈ X, S.sat w φ) → S.sat w α := Iff.rfl

/-- Every premise is a consequence. -/
theorem subset_Cn : X ⊆ S.Cn X := S.Cn.le_closure X

/-- More premises have more consequences. -/
theorem Cn_mono (h : X ⊆ Y) : S.Cn X ⊆ S.Cn Y := S.Cn.monotone h

variable (S) in
/-- A deductively closed set of formulas. -/
def IsTheory (X : Set F) : Prop := S.Cn X ⊆ X

/-- The consequences of a set are a theory. -/
theorem isTheory_Cn : S.IsTheory (S.Cn X) := (S.Cn.idempotent X).le

/-- A theory is the set of its own consequences. -/
theorem IsTheory.Cn_eq (h : S.IsTheory X) : S.Cn X = X := h.antisymm subset_Cn

/-- A theory that contains `X` contains all consequences of `X`. -/
theorem IsTheory.Cn_subset (h : S.IsTheory Y) (hXY : X ⊆ Y) : S.Cn X ⊆ Y := (Cn_mono hXY).trans h

/-- What is true in all worlds of a set is a theory. -/
theorem isTheory_theoryOf (V : Set U) : S.IsTheory (S.theoryOf V) :=
  fun _ h w hw => h w fun _ hφ => hφ w hw

theorem IsTheory.inter (hX : S.IsTheory X) (hY : S.IsTheory Y) : S.IsTheory (X ∩ Y) :=
  fun _ h => ⟨hX (Cn_mono Set.inter_subset_left h), hY (Cn_mono Set.inter_subset_right h)⟩

/-- An intersection of theories is a theory. -/
theorem isTheory_sInter {C : Set (Set F)} (h : ∀ X ∈ C, S.IsTheory X) : S.IsTheory (⋂₀ C) :=
  fun _ hφ X hX => h X hX (Cn_mono (Set.sInter_subset_of_mem hX) hφ)

/-- A theory is closed under modus ponens. -/
theorem IsTheory.mp (hX : S.IsTheory X) (h : S.imp α β ∈ X) (hα : α ∈ X) : β ∈ X :=
  hX fun w hw => (S.sat_imp w α β).mp (hw _ h) (hw _ hα)

theorem IsTheory.of_bot (hX : S.IsTheory X) (h : S.bot ∈ X) (α : F) : α ∈ X :=
  hX fun w hw => absurd (hw _ h) (S.not_sat_bot w)

/-- Adding `α` makes a theory inconsistent only if the theory contains `¬α`. -/
theorem IsTheory.bot_mem_Cn_insert (hX : S.IsTheory X) :
    S.bot ∈ S.Cn (insert α X) ↔ S.neg α ∈ X := by
  refine ⟨fun h => hX fun w hw => sat_neg.mpr fun hα => S.not_sat_bot w (h w ?_), fun h => ?_⟩
  · rintro φ (rfl | hφ)
    exacts [hα, hw φ hφ]
  · exact isTheory_Cn.mp (subset_Cn (.inr h)) (subset_Cn (.inl rfl))

/-! ### Compactness -/

variable (S) in
/-- A consequence of a set already follows from a finite part of it. -/
def Compact : Prop := ∀ X α, α ∈ S.Cn X → ∃ Y ⊆ X, Y.Finite ∧ α ∈ S.Cn Y

/-- Compactness in the form of Kraus, Lehmann and Magidor: a set of formulas has a model if each of
its finite subsets has one. -/
theorem compact_iff_satisfiable : S.Compact ↔
    ∀ X, (∀ Y ⊆ X, Y.Finite → (S.modelsOf Y).Nonempty) → (S.modelsOf X).Nonempty := by
  constructor
  · intro h X hX
    by_contra hn
    have hbot : S.bot ∈ S.Cn X := fun w hw => absurd ⟨w, hw⟩ hn
    obtain ⟨Y, hYX, hfin, hY⟩ := h X _ hbot
    obtain ⟨w, hw⟩ := hX Y hYX hfin
    exact S.not_sat_bot w (hY w hw)
  · intro h X α hα
    by_contra! hn
    obtain ⟨w, hw⟩ := h (insert (S.neg α) X) fun Y hY hfin => by
      have := hn (Y \ {S.neg α}) (by
        rintro φ ⟨hφ, hne⟩
        exact (hY hφ).resolve_left hne) hfin.sdiff
      simp only [mem_Cn, not_forall] at this
      obtain ⟨w, hw, hα⟩ := this
      refine ⟨w, fun φ hφ => ?_⟩
      by_cases he : φ = S.neg α
      · exact he ▸ sat_neg.mpr hα
      · exact hw φ ⟨hφ, he⟩
    exact sat_neg.mp (hw _ (.inl rfl)) (hα w fun φ hφ => hw φ (.inr hφ))

/-- With finitely many worlds the logic is compact. -/
theorem compact_of_finite [Finite U] (S : Semantics U F) : S.Compact := by
  classical
  intro X α h
  have key : ∀ w, ∃ φ, (φ ∈ X ∧ ¬ S.sat w φ) ∨ ∀ φ ∈ X, S.sat w φ := fun w => by
    by_cases hw : ∀ φ ∈ X, S.sat w φ
    · exact ⟨S.bot, .inr hw⟩
    · push Not at hw
      exact hw.imp fun φ hφ => .inl hφ
  choose f hf using key
  refine ⟨Set.range f ∩ X, Set.inter_subset_right, (Set.finite_range f).inter_of_left X,
    fun w hw => ?_⟩
  rcases hf w with h' | h'
  · exact absurd (hw _ ⟨⟨w, rfl⟩, h'.1⟩) h'.2
  · exact h w h'

/-- In a compact logic the union of a nonempty chain of theories is a theory. -/
theorem Compact.isTheory_sUnion (hS : S.Compact) {C : Set (Set F)} (hne : C.Nonempty)
    (hC : IsChain (· ⊆ ·) C) (h : ∀ X ∈ C, S.IsTheory X) : S.IsTheory (⋃₀ C) := by
  intro α hα
  obtain ⟨Y, hY, hfin, hαY⟩ := hS _ _ hα
  obtain ⟨X, hX, hYX⟩ := hC.directedOn.exists_mem_subset_of_finite_of_subset_sUnion hne hfin hY
  exact ⟨X, hX, h X hX (Cn_mono hYX hαY)⟩

/-! ### Finite sets of worlds as formulas -/

/-- The finite sets of worlds as formulas. A formula is true in its members. -/
def finsets (U : Type*) [Fintype U] [DecidableEq U] : Semantics U (Finset U) where
  sat w A := w ∈ A
  bot := ∅
  imp A B := Aᶜ ∪ B
  not_sat_bot := Finset.notMem_empty
  sat_imp w A B := by simp [imp_iff_not_or]

instance (U : Type*) [Fintype U] [DecidableEq U] (w : U) (A : Finset U) :
    Decidable ((finsets U).sat w A) := inferInstanceAs (Decidable (w ∈ A))

end Semantics

/-! ### Classical propositional logic -/

/-- Formulas of propositional logic over the atoms `P`. -/
inductive Formula (P : Type*) where
  /-- An atomic formula. -/
  | atom (p : P)
  /-- Falsity. -/
  | bot
  /-- Material implication. -/
  | imp (φ ψ : Formula P)
  deriving DecidableEq

namespace Formula

variable {P : Type*}

/-- Truth in a valuation, as a Boolean. -/
def eval (v : P → Bool) : Formula P → Bool
  | atom p => v p
  | bot => false
  | imp φ ψ => !φ.eval v || ψ.eval v

variable (P) in
/-- Classical propositional logic: the worlds are the valuations. -/
def classical : Semantics (P → Bool) (Formula P) where
  sat v φ := φ.eval v = true
  bot := bot
  imp := imp
  not_sat_bot := by simp [eval]
  sat_imp := by simp [eval, imp_iff_not_or]

instance (v : P → Bool) (φ : Formula P) : Decidable ((classical P).sat v φ) :=
  inferInstanceAs (Decidable (φ.eval v = true))

@[simp] theorem sat_atom {v : P → Bool} {p : P} : (classical P).sat v (atom p) ↔ v p = true :=
  Iff.rfl

theorem continuous_eval (φ : Formula P) : Continuous fun v : P → Bool => φ.eval v := by
  induction φ with
  | atom p => exact continuous_apply p
  | bot => exact continuous_const
  | imp φ ψ ihφ ihψ =>
    exact (continuous_of_discreteTopology (f := fun p : Bool × Bool => !p.1 || p.2)).comp
      (ihφ.prodMk ihψ)

/-- Classical propositional logic is compact, for any number of atoms. -/
theorem compact_classical : (classical P).Compact := by
  intro X φ h
  have hcl : ∀ ψ : X, IsClosed {v : P → Bool | ψ.1.eval v = true} := fun ψ =>
    (isClosed_discrete {true}).preimage ψ.1.continuous_eval
  have hK : IsCompact {v : P → Bool | φ.eval v = false} :=
    ((isClosed_discrete {false}).preimage φ.continuous_eval).isCompact
  obtain ⟨u, hu⟩ := hK.elim_finite_subfamily_closed _ hcl (by
    refine Set.disjoint_left.mpr fun v hv hX => ?_
    have := h v fun ψ hψ => Set.mem_iInter.mp hX ⟨ψ, hψ⟩
    exact absurd (hv.symm.trans this) (by decide))
  refine ⟨(↑) '' (u : Set X), by rintro _ ⟨ψ, -, rfl⟩; exact ψ.2, u.finite_toSet.image _, ?_⟩
  intro v hv
  by_contra hn
  have hv' : v ∈ {v | φ.eval v = false} := Bool.eq_false_iff.mpr hn
  exact Set.disjoint_left.mp hu hv' (Set.mem_iInter₂.mpr fun ψ hψ => hv _ ⟨ψ, hψ, rfl⟩)

end Formula

end NonmonotonicLogic
