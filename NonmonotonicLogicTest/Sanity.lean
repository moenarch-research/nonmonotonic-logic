/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import NonmonotonicLogic

/-! Sanity checks: the definitions have instances and non-instances, and the hypotheses of the main
theorems can be met and are needed. -/

namespace NonmonotonicLogicTest.Sanity

open NonmonotonicLogic Semantics

/-! ### Compactness -/

/-- The sets of numbers as formulas. -/
def sets : Semantics ℕ (Set ℕ) where
  sat w A := w ∈ A
  bot := ∅
  imp A B := {w | w ∈ A → w ∈ B}
  not_sat_bot := Set.notMem_empty
  sat_imp _ _ _ := Iff.rfl

/-- "Almost all elements of `A` are in `B`." -/
def Almost (A B : Set ℕ) : Prop := (A \ B).Finite

theorem and_eq (A B : Set ℕ) : sets.and A B = A ∩ B := Set.ext fun _ => sat_and (S := sets)

theorem or_eq (A B : Set ℕ) : sets.or A B = A ∪ B := Set.ext fun _ => sat_or (S := sets)

theorem almost_isPreferential : IsPreferential sets Almost where
  refl A := by simp [Almost]
  left_equiv h₁ h₂ h := (Set.Subset.antisymm h₁ h₂) ▸ h
  right_weakening h₁ h := h.subset (Set.sdiff_subset_sdiff_right h₁)
  cut {A B C} h₁ h₂ := by
    rw [and_eq] at h₁
    refine (h₁.union h₂).subset fun w hw => ?_
    by_cases hB : w ∈ B
    exacts [.inl ⟨⟨hw.1, hB⟩, hw.2⟩, .inr ⟨hw.1, hB⟩]
  cautious {A B C} _ h₂ := by
    rw [and_eq]
    exact h₂.subset fun w hw => ⟨hw.1.1, hw.2⟩
  or {A B C} h₁ h₂ := by
    rw [or_eq]
    exact (h₁.union h₂).subset fun w hw => hw.1.imp (⟨·, hw.2⟩) (⟨·, hw.2⟩)

/-- Compactness is needed in the representation theorems. "Almost all" satisfies system P, but no
cumulative model describes it, and so no preferential one. Almost all numbers are above each given
number, and none is above all. -/
theorem almost_no_model (M : CumulativeModel sets) : M.Cons ≠ Almost := by
  intro hM
  have hbot : M.Cons Set.univ ∅ := fun s hs => by
    obtain ⟨n, hn⟩ := M.label_nonempty s
    have h : M.Cons Set.univ {m | n < m} := by
      rw [hM]
      refine (Set.finite_Iic n).subset fun m hm => ?_
      exact not_lt.mp (show ¬ n < m from hm.2)
    exact absurd (h s hs n hn : n < n) (lt_irrefl n)
  rw [hM, Almost, Set.sdiff_empty] at hbot
  exact Set.infinite_univ hbot

/-- In particular this logic is not compact. -/
example : ¬ sets.Compact := fun h => by
  obtain ⟨M, hM⟩ := (isCumulative_iff h).mp almost_isPreferential.toIsCumulative
  exact almost_no_model M hM

/-- Propositional logic with infinitely many atoms is compact, and has infinitely many worlds. So
the representation theorems apply beyond the finite case. -/
example : (Formula.classical ℕ).Compact ∧ Infinite (ℕ → Bool) :=
  ⟨Formula.compact_classical, inferInstance⟩

/-! ### Smoothness -/

/-- The numbers, with the larger ones preferred, are not smooth: no number is minimal. -/
example : ¬ Smooth (fun m n : ℕ => n < m) Set.univ := fun h => by
  have hno : ∀ n, ¬ IsMinimalIn (fun m n : ℕ => n < m) Set.univ n :=
    fun n hn => hn.2 (n + 1) trivial n.lt_succ_self
  rcases h 0 trivial with h0 | ⟨n, hn, -⟩
  exacts [hno 0 h0, hno n hn]

/-- A well-founded relation that is not transitive need not make all sets smooth: in `0 ≺ 1 ≺ 2`
the element `2` is neither minimal nor directly above a minimal one. -/
example : ¬ Smooth (fun s t : Fin 3 => s.val + 1 = t.val) Set.univ := fun h => by
  have key : ¬ ((∀ t : Fin 3, ¬ t.val + 1 = 2) ∨
      ∃ t : Fin 3, (∀ r : Fin 3, ¬ r.val + 1 = t.val) ∧ t.val + 1 = 2) := by decide
  exact key ((h 2 trivial).imp (fun h t => h.2 t trivial)
    fun ⟨t, ht, h2⟩ => ⟨t, fun r => ht.2 r trivial, h2⟩)

/-! ### Rules -/

/-- Entailment satisfies all rules, in every semantics. So does the relation that holds always. -/
theorem entails_isRational {U F : Type*} (S : Semantics U F) : IsRational S S.Entails where
  refl _ _ := id
  left_equiv _ h₂ h w hw := h w (h₂ w hw)
  right_weakening h₁ h w hw := h₁ w (h w hw)
  cut h₁ h₂ w hw := h₁ w (sat_and.mpr ⟨hw, h₂ w hw⟩)
  cautious _ h₂ w hw := h₂ w (sat_and.mp hw).1
  or h₁ h₂ w hw := (sat_or.mp hw).elim (h₁ w) (h₂ w)
  rational h _ w hw := h w (sat_and.mp hw).1

example {U F : Type*} (S : Semantics U F) : IsRational S fun _ _ => True :=
  { refl := fun _ => trivial, left_equiv := fun _ _ => id, right_weakening := fun _ => id
    cut := fun _ => id, cautious := fun _ => id, or := fun _ => id
    rational := fun _ _ => trivial }

/-- The relation that never holds is not cumulative. -/
example {U F : Type*} (S : Semantics U F) : ¬ IsCumulative S fun _ _ => False :=
  fun h => h.refl S.bot

/-- Entailment is the least cumulative relation. -/
example {U F : Type*} {S : Semantics U F} {R : F → F → Prop} (h : IsCumulative S R) {α β : F}
    (hαβ : S.Entails α β) : R α β := h.of_entails hαβ

/-- A monotonic relation need not be entailment: "almost all" is monotonic, and so transitive. -/
example : (∀ α β γ, sets.Entails α β → Almost β γ → Almost α γ) ∧
    (∀ α β γ, Almost α β → Almost β γ → Almost α γ) ∧ ¬ ∀ α β, Almost α β → sets.Entails α β := by
  have h : ∀ α β γ, sets.Entails α β → Almost β γ → Almost α γ :=
    fun α β γ h₁ h₂ => h₂.subset (Set.sdiff_subset_sdiff_left (show α ⊆ β from h₁))
  refine ⟨h, (almost_isPreferential.toIsCumulative.tfae_monotone.out 1 3).mp h, fun hn => ?_⟩
  exact hn {0} ∅ ((Set.finite_singleton 0).subset Set.sdiff_subset) 0 rfl

/-! ### Derivations -/

/-- From the empty knowledge base exactly the entailments can be derived. -/
example {U F : Type*} {S : Semantics U F} {α β : F} :
    Derivable S (fun _ _ => False) α β ↔ S.Entails α β :=
  ⟨fun h => h.least (entails_isRational S).toIsPreferential fun _ _ => False.elim,
    fun h => .right_weakening h (.refl α)⟩

/-! ### Default logic -/

/-- Extensions need not exist and need not be unique, and the set of all formulas is one only if
the facts are inconsistent. -/
example : (extensionModels (finsets Bool) [] [⟨Finset.univ, [{true}], {false}⟩]).card = 0 ∧
    (extensionModels (finsets Bool) [] [.normal Finset.univ {true},
      .normal Finset.univ {false}]).card = 2 ∧
    extensionModels (finsets Bool) [{true}, {false}] [.normal Finset.univ {true}] = {∅} := by
  decide +kernel

/-- `isExtension_univ_iff` needs that every default has a justification: the default `: / ⊥` makes
consistent facts inconsistent. -/
example : extensionModels (finsets Bool) [] [⟨Finset.univ, [], ∅⟩] = {∅} := by decide +kernel

/-- Semi-monotonicity fails for defaults that are not normal. By `: ¬q / p` there is one extension,
with `p`. If `: q / q` is added there is one extension, with `q` and without `p`. The worlds are
the pairs of truth values of `p` and `q`. -/
example :
    let p : Finset (Bool × Bool) := {(true, true), (true, false)}
    let q : Finset (Bool × Bool) := {(true, true), (false, true)}
    extensionModels (finsets (Bool × Bool)) [] [⟨Finset.univ, [qᶜ], p⟩] = {p} ∧
    extensionModels (finsets (Bool × Bool)) []
      [⟨Finset.univ, [qᶜ], p⟩, .normal Finset.univ q] = {q} := by decide +kernel

/-- Different extensions can be consistent with each other if the defaults are not normal: the
defaults `: ¬p / q` and `: ¬q / p` have the two extensions given by `q` and by `p`. So normality is
needed in `IsNormal.eq_of_consistent`. -/
example :
    let p : Finset (Bool × Bool) := {(true, true), (true, false)}
    let q : Finset (Bool × Bool) := {(true, true), (false, true)}
    extensionModels (finsets (Bool × Bool)) []
      [⟨Finset.univ, [pᶜ], q⟩, ⟨Finset.univ, [qᶜ], p⟩] = {p, q} ∧ (p ∩ q).Nonempty := by
  decide +kernel

/-- An unsupported belief is no extension, although it is closed under the default `p : p / p`.
This is why extensions have to be the least closed sets. -/
example :
    let T : DefaultTheory (Finset Bool) := .ofList [] [.normal {true} {true}]
    T.Closed (finsets Bool) ((finsets Bool).Cn {{true}}) ((finsets Bool).Cn {{true}}) ∧
      extensionModels (finsets Bool) [] [.normal {true} {true}] = {Finset.univ} := by
  refine ⟨⟨by simp [DefaultTheory.ofList], isTheory_Cn, fun d hd hp _ => ?_⟩, by decide +kernel⟩
  rw [List.mem_singleton.mp hd] at hp ⊢
  exact hp

end NonmonotonicLogicTest.Sanity
