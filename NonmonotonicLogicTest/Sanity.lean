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

/-! ### The rule Loop, and the models that separate the systems -/

/-- In `loopModel` the states `0`, `1`, `2` form a circle, `3` is below them, and nothing is below
`3`. In `s < 3` only the world `s` is possible, in `3` every world. -/
example : loopPrec 1 0 ∧ loopPrec 2 1 ∧ loopPrec 0 2 ∧ ¬ loopPrec 0 1 ∧
    (∀ s, loopPrec 3 s = decide (s ≠ 3)) ∧ (∀ s, ¬ loopPrec s 3) ∧
    loopLabel 0 = {0} ∧ loopLabel 1 = {1} ∧ loopLabel 2 = {2} ∧ loopLabel 3 = Finset.univ := by
  decide

/-- Its preference is not transitive, so that the model is not ordered. `orModel` is ordered. -/
example : ¬ loopModel.IsOrdered ∧ orModel.IsOrdered := by
  refine ⟨fun h => ?_, orModel_isOrdered⟩
  have h20 : loopModel.prec (2 : Fin 4) (0 : Fin 4) :=
    h.trans (s := (1 : Fin 4)) (by decide : loopPrec 2 1) (by decide : loopPrec 1 0)
  exact absurd h20 (by decide : ¬ loopPrec 2 0)

/-- What `loopModel` satisfies: three assertions in a circle, which can be followed in one direction
only. This contradicts Loop. -/
example : loopModel.Cons {0, 1} {1, 2} ∧ loopModel.Cons {1, 2} {2, 0} ∧
    loopModel.Cons {2, 0} {0, 1} ∧ ¬ loopModel.Cons {0, 1} {2, 0} ∧
    ¬ IsCumulativeLoop (finsets (Fin 3)) loopModel.Cons := by
  have key : ∀ α β : Finset (Fin 3), loopModel.Cons α β ↔
      ∀ s : Fin 4, (loopLabel s ⊆ α ∧ ∀ t : Fin 4, loopLabel t ⊆ α → ¬ loopPrec t s) →
        loopLabel s ⊆ β := fun _ _ => Iff.rfl
  have h : loopModel.Cons {0, 1} {1, 2} ∧ loopModel.Cons {1, 2} {2, 0} ∧
      loopModel.Cons {2, 0} {0, 1} ∧ ¬ loopModel.Cons {0, 1} {2, 0} := by
    simp only [key]; decide +kernel
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, fun hl =>
    h.2.2.2 (hl.loop ((Relation.ReflTransGen.single h.1).tail h.2.1) h.2.2.1)⟩

/-- Entailment satisfies Loop. -/
example {U F : Type*} (S : Semantics U F) : IsCumulativeLoop S S.Entails :=
  (entails_isRational S).isCumulativeLoop

/-- In the second state of `orModel` the worlds `0` and `1` are possible. So a formula can fail
there together with its negation. From `0 ∨ 2` and from `1 ∨ 2` follows `2`, and from
`0 ∨ 1 ∨ 2` it does not. -/
example : orModel.Holds false {0, 1} ∧ ¬ orModel.Holds false {0} ∧
    ¬ orModel.Holds false ((finsets (Fin 3)).neg {0}) ∧
    orModel.Holds true {2} ∧ ¬ orModel.Holds true {0, 1} ∧
    orModel.Cons {0, 2} {2} ∧ orModel.Cons {1, 2} {2} ∧ ¬ orModel.Cons Finset.univ {2} := by
  have hh : ∀ (s : Bool) (α : Finset (Fin 3)), orModel.Holds s α ↔
      ∀ w : Fin 3, (s = true ↔ w = 2) → w ∈ α := fun _ _ => Iff.rfl
  have key : ∀ α β : Finset (Fin 3), orModel.Cons α β ↔
      ∀ s : Bool, orModel.Holds s α → orModel.Holds s β :=
    fun _ _ => forall_congr' fun _ => ⟨fun h hs => h ⟨hs, fun _ _ => id⟩, fun h hs => h hs.1⟩
  have hall : (∀ w : Fin 3, w ≠ 2 → w ∈ ({0, 1} : Finset (Fin 3))) ∧
      (∀ α β : Finset (Fin 3), (orModel.Cons α β ↔
        ((0 ∈ α ∧ 1 ∈ α) → (0 ∈ β ∧ 1 ∈ β)) ∧ (2 ∈ α → 2 ∈ β))) ∧
      (∀ α : Finset (Fin 3), orModel.Holds false α ↔ 0 ∈ α ∧ 1 ∈ α) ∧
      ∀ α : Finset (Fin 3), orModel.Holds true α ↔ 2 ∈ α := by
    simp [key, hh, Fin.forall_fin_succ]
  simp only [hall.2.1, hall.2.2.1, hall.2.2.2]
  decide +kernel

/-- In a preferential model every formula or its negation holds in each state. -/
example {U F : Type*} {S : Semantics U F} (M : PreferentialModel S)
    (s : M.toCumulativeModel.State) (α : F) :
    M.toCumulativeModel.Holds s α ↔ ¬ M.toCumulativeModel.Holds s (S.neg α) := by
  simp [CumulativeModel.Holds, PreferentialModel.toCumulativeModel]

/-! ### The canonical models -/

/-- The states of both canonical models are the pairs of a formula and a normal world for it. For
entailment these are the worlds in which the formula is true. -/
example {U F : Type*} {S : Semantics U F} (α : F) (w : U) :
    w ∈ normal S S.Entails α ↔ S.sat w α :=
  ⟨fun h => h α fun _ => id, fun h _ hβ => hβ w h⟩

/-- For entailment the ranked model has only one rank: no state is preferred to another. -/
example {U F : Type*} {S : Semantics U F} (hS : S.Compact)
    (s t : ((entails_isRational S).model hS).State) :
    ¬ ((entails_isRational S).model hS).prec s t := fun h =>
  have ht : S.sat t.1.2 t.1.1 := t.2 _ fun _ => id
  sat_neg.mp (h t.1.2 (sat_or.mpr (.inr ht))) ht

/-- The preferential model of the same relation is different: it prefers weaker formulas, if the
world is not among those of the other formula. -/
example {U F : Type*} {S : Semantics U F} (hS : S.Compact)
    (s t : ((entails_isRational S).toIsPreferential.model hS).State) :
    ((entails_isRational S).toIsPreferential.model hS).prec s t ↔
      S.Entails t.1.1 s.1.1 ∧ ¬ S.sat s.1.2 t.1.1 :=
  and_congr_left' ⟨fun h w hw => h w (sat_or.mpr (.inr hw)),
    fun h w hw => (sat_or.mp hw).elim id (h w)⟩

/-- The two worlds `false` and `true`, of which `false` is the more normal one. -/
def twoRanks : PreferentialModel (finsets Bool) :=
  finiteModel (U := Bool) (· < ·) (by decide) lt_trans

theorem twoRanks_isRational : IsRational (finsets Bool) twoRanks.Cons :=
  PreferentialModel.IsRanked.isRational fun {r s t} =>
    (by decide : ∀ r s t : Bool, r < t → r < s ∨ s < t) r s t

theorem twoRanks_cons : ∀ α β : Finset Bool, twoRanks.Cons α β ↔
    ∀ s : Bool, (s ∈ α ∧ ∀ t ∈ α, ¬ t < s) → s ∈ β := fun _ _ => Iff.rfl

/-- The ranked model of this relation puts the states in the same order: `false`, as a normal world
for `⊤`, is below `true`, as a normal world for `{true}`, and not conversely. The world `true` is
not normal for `⊤`. -/
example (h₀ : false ∈ normal (finsets Bool) twoRanks.Cons Finset.univ)
    (h₁ : true ∈ normal (finsets Bool) twoRanks.Cons {true}) :
    let M := twoRanks_isRational.model (compact_of_finite _)
    M.prec ⟨(Finset.univ, false), h₀⟩ ⟨({true}, true), h₁⟩ ∧
    ¬ M.prec ⟨({true}, true), h₁⟩ ⟨(Finset.univ, false), h₀⟩ ∧
    true ∉ normal (finsets Bool) twoRanks.Cons Finset.univ := by
  have hu : twoRanks.Cons Finset.univ {false} := (twoRanks_cons _ _).mpr (by decide)
  have h : twoRanks.Cons ((finsets Bool).or Finset.univ {true}) ((finsets Bool).neg {true}) ∧
      ¬ twoRanks.Cons ((finsets Bool).or {true} Finset.univ)
        ((finsets Bool).neg Finset.univ) := by
    simp only [twoRanks_cons]; decide
  refine ⟨h.1, h.2, fun h => ?_⟩
  exact absurd (show true ∈ ({false} : Finset Bool) from h _ hu) (by decide)

/-- The two hypotheses of the last example hold. -/
example : false ∈ normal (finsets Bool) twoRanks.Cons Finset.univ ∧
    true ∈ normal (finsets Bool) twoRanks.Cons {true} := by
  constructor
  · exact fun β h => (twoRanks_cons _ β).mp h false
      ⟨Finset.mem_univ _, by decide⟩
  · exact fun β h => (twoRanks_cons _ β).mp h true ⟨by decide, by decide⟩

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

/-- When a default applies: its prerequisite has to be true in all worlds of the beliefs, and each
justification in some world of the set against which it is tested. -/
example :
    let d : Default (Finset (Fin 3)) := ⟨{0, 1}, [{1}, {2}], {0}⟩
    d.Applies (finsets (Fin 3)) {1, 2} {0, 1} ∧ ¬ d.Applies (finsets (Fin 3)) {1, 2} {0, 2} ∧
    ¬ d.Applies (finsets (Fin 3)) {0, 1} {0, 1} ∧
    shrink (finsets (Fin 3)) [d] {1, 2} {0, 1} = {0} ∧
    shrink (finsets (Fin 3)) [d] {0, 1} {0, 1} = {0, 1} ∧
    factModels (finsets (Fin 3)) [{0, 1}, {1, 2}] = {1} := by decide +kernel

/-- The operator, on the defaults `: p / p` and `: ¬p / ¬p`. Tested against no beliefs both apply,
which gives a contradiction. Tested against `p` only the first applies. Tested against a
contradiction neither does. -/
example : let ds : List (Default (Finset Bool)) :=
      [.normal Finset.univ {true}, .normal Finset.univ {false}]
    gammaModels (finsets Bool) [] ds Finset.univ = ∅ ∧
    gammaModels (finsets Bool) [] ds {true} = {true} ∧
    gammaModels (finsets Bool) [] ds ∅ = Finset.univ := by decide +kernel

/-! ### Extensions in steps -/

/-- The facts say that we are in `0`, `1` or `2`. The first default leads to `0` or `1`, the second
from there to `0`. -/
def twoSteps : DefaultTheory (Finset (Fin 4)) :=
  .ofList [{0, 1, 2}] [.normal {0, 1} {0}, .normal {0, 1, 2} {0, 1}]

/-- The conclusion of the second default comes at step 1, the one of the first at step 2, and
nothing contradicts it. -/
example :
    let E := (finsets (Fin 4)).Cn {{0}}
    twoSteps.stage (finsets (Fin 4)) E 0 = {{0, 1, 2}} ∧
    {0, 1} ∉ twoSteps.stage (finsets (Fin 4)) E 0 ∧
    {0, 1} ∈ twoSteps.stage (finsets (Fin 4)) E 1 ∧
    {0} ∉ twoSteps.stage (finsets (Fin 4)) E 1 ∧
    {0} ∈ twoSteps.stage (finsets (Fin 4)) E 2 ∧
    ∀ n, {1} ∉ twoSteps.stage (finsets (Fin 4)) E n := by
  intro E
  have hE : ∀ φ : Finset (Fin 4), φ ∈ E ↔ 0 ∈ φ := fun φ =>
    ⟨fun h => h 0 fun _ hψ => hψ ▸ (Finset.mem_singleton_self 0 : (0 : Fin 4) ∈ ({0} : Finset _)),
      fun h w hw => (Finset.mem_singleton.mp (hw {0} rfl) : w = 0) ▸ h⟩
  have h0 : twoSteps.stage (finsets (Fin 4)) E 0 = {{0, 1, 2}} := by
    ext φ
    change φ ∈ [{0, 1, 2}] ↔ _
    simp
  have hJ : ∀ α γ : Finset (Fin 4), 0 ∈ γ →
      (Default.normal α γ).Justified (finsets (Fin 4)) E := fun α γ hγ β hβ h => by
    rw [List.mem_singleton.mp hβ, hE] at h
    exact sat_neg.mp (show (finsets (Fin 4)).sat 0 _ from h) hγ
  have h1 : {0, 1} ∈ twoSteps.stage (finsets (Fin 4)) E 1 :=
    .inr ⟨.normal {0, 1, 2} {0, 1}, ⟨by simp [twoSteps, DefaultTheory.ofList],
      h0 ▸ rfl, hJ _ _ (by decide)⟩, rfl⟩
  refine ⟨h0, ?_, h1, ?_, ?_, ?_⟩
  · rw [h0]
    exact (by decide : ({0, 1} : Finset (Fin 4)) ≠ {0, 1, 2})
  · rintro (h | ⟨d, ⟨hd, hp, -⟩, hc⟩)
    · refine absurd (h (1 : Fin 4) fun φ hφ => ?_) (by decide : (1 : Fin 4) ∉ ({0} : Finset _))
      rw [h0] at hφ
      exact hφ ▸ (by decide : (1 : Fin 4) ∈ ({0, 1, 2} : Finset _))
    · rw [h0] at hp
      rcases List.mem_pair.mp hd with rfl | rfl
      · exact absurd (Set.mem_singleton_iff.mp hp)
          (by decide : ({0, 1} : Finset (Fin 4)) ≠ {0, 1, 2})
      · exact absurd hc (by decide : ({0, 1} : Finset (Fin 4)) ≠ {0})
  · exact .inr ⟨.normal {0, 1} {0}, ⟨by simp [twoSteps, DefaultTheory.ofList], h1,
      hJ _ _ (by decide)⟩, rfl⟩
  · -- `0` stays possible at every step
    have key : ∀ n, ∀ φ ∈ twoSteps.stage (finsets (Fin 4)) E n, (0 : Fin 4) ∈ φ := by
      intro n
      induction n with
      | zero => rw [h0]; rintro φ rfl; decide
      | succ n ih =>
        rintro φ (h | ⟨d, ⟨hd, -, -⟩, rfl⟩)
        · exact h (0 : Fin 4) ih
        · rcases List.mem_pair.mp hd with rfl | rfl <;> decide
    exact fun n h => absurd (key n _ h) (by decide)

end NonmonotonicLogicTest.Sanity
