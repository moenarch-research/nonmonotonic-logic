/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Order.Antisymmetrization
public import NonmonotonicLogic.Rules

/-!
# Preferential models

A model has states, which are compared by a relation of preference: `s ≺ t` says that `s` is more
normal than `t`. A formula `β` is a normal consequence of `α` if it holds in all minimal states
among those in which `α` holds.

* `CumulativeModel`: a state is labelled with a nonempty set of worlds, those that are thought
  possible in it. A formula holds in the state if it is true in all of them. The relation is
  arbitrary, but it has to be *smooth*: a state in which `α` holds is minimal among them, or there
  is a minimal one below it.
* `CumulativeModel.IsOrdered`: the relation is a strict partial order.
* `PreferentialModel`: a state is labelled with one world, and the relation is a strict partial
  order.
* `PreferentialModel.IsRanked`: the states are ordered by rank. `isRanked_iff` gives the description
  by a function into a linear order.

The theorems `isCumulative`, `isCumulativeLoop`, `isPreferential` and `isRational` say that the
consequence relation of each kind of model satisfies the corresponding rules.

## References

* S. Kraus, D. Lehmann, M. Magidor, *Nonmonotonic reasoning, preferential models and cumulative
  logics*, Artificial Intelligence 44 (1990)
* D. Lehmann, M. Magidor, *What does a conditional knowledge base entail?*, Artificial Intelligence
  55 (1992)
-/

@[expose] public section

namespace NonmonotonicLogic

universe u

variable {U F : Type*}

/-- `s` is a minimal element of `P`: it belongs to `P`, and nothing in `P` is below it. -/
def IsMinimalIn {σ : Type*} (prec : σ → σ → Prop) (P : Set σ) (s : σ) : Prop :=
  s ∈ P ∧ ∀ t ∈ P, ¬ prec t s

/-- `P` is smooth: each of its elements is minimal in `P` or has a minimal element of `P` below
it. -/
def Smooth {σ : Type*} (prec : σ → σ → Prop) (P : Set σ) : Prop :=
  ∀ s ∈ P, IsMinimalIn prec P s ∨ ∃ t, IsMinimalIn prec P t ∧ prec t s

/-- If the relation is well-founded and transitive, every set is smooth. -/
theorem smooth_of_wellFounded {σ : Type*} {prec : σ → σ → Prop} (hwf : WellFounded prec)
    (htrans : ∀ {r s t}, prec r s → prec s t → prec r t) (P : Set σ) : Smooth prec P := by
  intro s
  induction s using hwf.induction with
  | _ s ih =>
    intro hs
    by_cases hmin : ∀ t ∈ P, ¬ prec t s
    · exact .inl ⟨hs, hmin⟩
    · push Not at hmin
      obtain ⟨t, ht, hts⟩ := hmin
      rcases ih t hts ht with hm | ⟨r, hr, hrt⟩
      · exact .inr ⟨t, hm, hts⟩
      · exact .inr ⟨r, hr, htrans hrt hts⟩

/-! ### Cumulative models -/

/-- A cumulative model. -/
structure CumulativeModel (S : Semantics U F) where
  /-- The states. -/
  State : Type u
  /-- The worlds that are possible in a state. -/
  label : State → Set U
  /-- Some world is possible in every state. -/
  label_nonempty : ∀ s, (label s).Nonempty
  /-- The first state is preferred to the second. -/
  prec : State → State → Prop
  /-- The states in which a formula holds form a smooth set. -/
  smooth : ∀ α, Smooth prec {s | ∀ w ∈ label s, S.sat w α}

namespace CumulativeModel

variable {S : Semantics U F} (M : CumulativeModel S) {α β : F}

/-- `α` holds in the state `s`: it is true in all worlds that are possible in `s`. -/
def Holds (s : M.State) (α : F) : Prop := ∀ w ∈ M.label s, S.sat w α

/-- The consequence relation of the model: `β` holds in all minimal states among those in which `α`
holds. -/
def Cons (α β : F) : Prop := ∀ s, IsMinimalIn M.prec {s | M.Holds s α} s → M.Holds s β

/-- The relation of the model is a strict partial order. -/
structure IsOrdered : Prop where
  /-- No state is preferred to itself. -/
  irrefl : ∀ s, ¬ M.prec s s
  /-- Preference is transitive. -/
  trans : ∀ {r s t}, M.prec r s → M.prec s t → M.prec r t

variable {M}

theorem holds_and {s : M.State} : M.Holds s (S.and α β) ↔ M.Holds s α ∧ M.Holds s β := by
  simp only [Holds, Semantics.sat_and]
  exact ⟨fun h => ⟨fun w hw => (h w hw).1, fun w hw => (h w hw).2⟩,
    fun h w hw => ⟨h.1 w hw, h.2 w hw⟩⟩

variable (M) in
/-- The consequence relation of a cumulative model satisfies system **C**. -/
theorem isCumulative : IsCumulative S M.Cons where
  refl _ _ hs := hs.1
  left_equiv h₁ h₂ h s hs := h s
    ⟨fun w hw => h₂ w (hs.1 w hw), fun t ht => hs.2 t fun w hw => h₁ w (ht w hw)⟩
  right_weakening h₁ h s hs w hw := h₁ w (h s hs w hw)
  cut h₁ h₂ s hs :=
    h₁ s ⟨holds_and.mpr ⟨hs.1, h₂ s hs⟩, fun t ht => hs.2 t (holds_and.mp ht).1⟩
  cautious {α β γ} h₁ h₂ s hs := by
    have hs' := holds_and.mp hs.1
    refine h₂ s ((M.smooth α s hs'.1).resolve_right ?_)
    rintro ⟨t, ht, hts⟩
    exact hs.2 t (holds_and.mpr ⟨ht.1, h₁ t ht⟩) hts

/-- If the relation of the model is a strict partial order, then the rule Loop holds as well. -/
theorem IsOrdered.isCumulativeLoop (hM : M.IsOrdered) : IsCumulativeLoop S M.Cons where
  toIsCumulative := M.isCumulative
  loop {α β} hαβ hβα s hs := by
    -- below `s` there is a minimal state for `β`, and it has to be `s` itself
    have key : ∃ t, IsMinimalIn M.prec {t | M.Holds t β} t ∧ (t = s ∨ M.prec t s) := by
      clear hβα
      induction hαβ with
      | refl => exact ⟨s, hs, .inl rfl⟩
      | @tail b c _ hbc ih =>
        obtain ⟨t, ht, hts⟩ := ih
        rcases M.smooth c t (hbc t ht) with hm | ⟨r, hr, hrt⟩
        · exact ⟨t, hm, hts⟩
        · refine ⟨r, hr, .inr ?_⟩
          rcases hts with rfl | hts
          · exact hrt
          · exact hM.trans hrt hts
    obtain ⟨t, ht, rfl | hts⟩ := key
    · exact ht.1
    · exact absurd hts (hs.2 t (hβα t ht))

end CumulativeModel

/-! ### Preferential models -/

/-- A preferential model. -/
structure PreferentialModel (S : Semantics U F) where
  /-- The states. -/
  State : Type u
  /-- The world of a state. -/
  label : State → U
  /-- The first state is preferred to the second. -/
  prec : State → State → Prop
  /-- No state is preferred to itself. -/
  irrefl : ∀ s, ¬ prec s s
  /-- Preference is transitive. -/
  trans : ∀ {r s t}, prec r s → prec s t → prec r t
  /-- The states in which a formula is true form a smooth set. -/
  smooth : ∀ α, Smooth prec {s | S.sat (label s) α}

namespace PreferentialModel

variable {S : Semantics U F} (M : PreferentialModel.{u} S) {α β : F}

/-- The consequence relation of the model: `β` is true in all minimal states among those in which
`α` is true. -/
def Cons (α β : F) : Prop :=
  ∀ s, IsMinimalIn M.prec {s | S.sat (M.label s) α} s → S.sat (M.label s) β

/-- A preferential model as a cumulative model, in which each state has one possible world. -/
def toCumulativeModel : CumulativeModel S where
  State := M.State
  label s := {M.label s}
  label_nonempty _ := Set.singleton_nonempty _
  prec := M.prec
  smooth α := by simpa only [Set.mem_singleton_iff, forall_eq] using M.smooth α

theorem toCumulativeModel_cons : M.toCumulativeModel.Cons = M.Cons := by
  funext α β
  simp only [CumulativeModel.Cons, CumulativeModel.Holds, toCumulativeModel,
    Set.mem_singleton_iff, forall_eq, Cons]

/-- The cumulative model of a preferential model is ordered: its preference is a strict partial
order. -/
theorem toCumulativeModel_isOrdered : M.toCumulativeModel.IsOrdered := ⟨M.irrefl, M.trans⟩

/-- The consequence relation of a preferential model satisfies system **P**. -/
theorem isPreferential : IsPreferential S M.Cons where
  toIsCumulative := M.toCumulativeModel_cons ▸ M.toCumulativeModel.isCumulative
  or {α β γ} h₁ h₂ s hs := by
    rcases Semantics.sat_or.mp hs.1 with h | h
    · exact h₁ s ⟨h, fun t ht => hs.2 t (Semantics.sat_or.mpr (.inl ht))⟩
    · exact h₂ s ⟨h, fun t ht => hs.2 t (Semantics.sat_or.mpr (.inr ht))⟩

/-- A ranked model: if a state `r` is below `t`, then every state `s` is above `r` or below `t`.
Lehmann and Magidor call such an order modular. -/
def IsRanked : Prop := ∀ {r s t}, M.prec r t → M.prec r s ∨ M.prec s t

variable {M}

/-- A model is ranked if and only if its states can be ranked in a linear order, so that `s` is
preferred to `t` if and only if its rank is lower. -/
theorem isRanked_iff : M.IsRanked ↔
    ∃ (Ω : Type u) (_ : LinearOrder Ω) (rank : M.State → Ω),
      ∀ s t, M.prec s t ↔ rank s < rank t := by
  classical
  constructor
  · intro h
    have hasymm : ∀ {s t}, M.prec s t → ¬ M.prec t s := fun h₁ h₂ => M.irrefl _ (M.trans h₁ h₂)
    let P : Preorder M.State :=
      { le := fun s t => ¬ M.prec t s
        lt := M.prec
        le_refl := M.irrefl
        le_trans := fun r s t h₁ h₂ h₃ => (h (s := s) h₃).elim h₂ h₁
        lt_iff_le_not_ge := fun s t =>
          ⟨fun hst => ⟨hasymm hst, not_not.mpr hst⟩, fun hst => not_not.mp hst.2⟩ }
    have htot : @Std.Total M.State (· ≤ ·) := ⟨fun s t => by
      by_contra! hn
      exact hasymm (not_not.mp hn.1) (not_not.mp hn.2)⟩
    exact ⟨Antisymmetrization M.State (· ≤ ·), inferInstance, toAntisymmetrization (· ≤ ·),
      fun s t => (show s < t ↔ _ from toAntisymmetrization_lt_toAntisymmetrization_iff.symm)⟩
  · rintro ⟨Ω, _, rank, hr⟩ r s t hrt
    rw [hr] at hrt ⊢
    rw [hr]
    exact (lt_or_ge (rank r) (rank s)).imp_right fun h => h.trans_lt hrt

/-- The consequence relation of a ranked model satisfies system **R**. -/
theorem IsRanked.isRational (hM : M.IsRanked) : IsRational S M.Cons where
  toIsPreferential := M.isPreferential
  rational {α β γ} h hβ s hs := by
    simp only [Cons, not_forall, Semantics.sat_neg, not_not] at hβ
    obtain ⟨t, ht, htβ⟩ := hβ
    refine h s ⟨(Semantics.sat_and.mp hs.1).1, fun r hr hrs => ?_⟩
    exact (hM (s := t) hrs).elim (ht.2 r hr) (hs.2 t (Semantics.sat_and.mpr ⟨ht.1, htβ⟩))

end PreferentialModel

end NonmonotonicLogic
