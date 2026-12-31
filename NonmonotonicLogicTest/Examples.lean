/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import NonmonotonicLogic

/-! Worked examples: birds, penguins, Nixon, and small default theories. -/

namespace NonmonotonicLogicTest.Examples

open NonmonotonicLogic Semantics

/-! ### Tweety with conditional assertions -/

/-- The atoms. -/
inductive Atom
  | bird
  | penguin
  | fly

/-- Birds. -/
abbrev b : Formula Atom := .atom .bird
/-- Penguins. -/
abbrev p : Formula Atom := .atom .penguin
/-- Things that fly. -/
abbrev f : Formula Atom := .atom .fly

/-- Propositional logic with these atoms. -/
abbrev L := Formula.classical Atom

/-- Penguins are normally birds, birds normally fly, penguins normally do not fly. -/
inductive Tweety : Formula Atom → Formula Atom → Prop
  | penguin_bird : Tweety p b
  | bird_fly : Tweety b f
  | penguin_not_fly : Tweety p (L.neg f)

/-- The more specific information wins: birds that are penguins normally do not fly. -/
example : Derivable L Tweety (L.and p b) (L.neg f) :=
  .cautious (.base .penguin_bird) (.base .penguin_not_fly)

/-- Birds are normally not penguins. -/
theorem bird_not_penguin : Derivable L Tweety b (L.neg p) := by
  have h : IsPreferential L (Derivable L Tweety) := Derivable.isPreferential
  -- among birds and penguins, normally every individual is a bird
  have h1 : Derivable L Tweety (L.or b p) b := h.or (h.refl b) (.base .penguin_bird)
  have h2 : Derivable L Tweety (L.or b p) (L.imp p (L.neg f)) :=
    h.weaken (fun w hw => sat_or.mpr (.inr hw)) (.base .penguin_not_fly)
  have h3 : Derivable L Tweety b (L.imp p (L.neg f)) :=
    h.restrict h1 (fun w hw => sat_or.mpr (.inl hw)) h2
  refine h.right_weakening (fun w hw => ?_) (h.and h3 (.base .bird_fly))
  simp only [sat_and, sat_imp, sat_neg] at hw ⊢
  tauto

/-- The three ranks of a ranked model of `Tweety`: birds that fly and are not penguins; then birds
that do not fly; then everything else. -/
def rank (v : Atom → Bool) : ℕ :=
  if v .bird && v .fly && !v .penguin then 0 else if v .bird && !v .fly then 1 else 2

/-- The ranked model. Its states are the valuations. -/
def tweetyModel : PreferentialModel L where
  State := Atom → Bool
  label := id
  prec v w := rank v < rank w
  irrefl _ := lt_irrefl _
  trans := lt_trans
  smooth _ := smooth_of_wellFounded (prec := fun v w : Atom → Bool => rank v < rank w)
    (measure rank).wf (fun h₁ h₂ => lt_trans h₁ h₂) _

theorem tweetyModel_isRanked : tweetyModel.IsRanked := fun {r s t} (h : rank r < rank t) =>
  show rank r < rank s ∨ rank s < rank t from
    (lt_or_ge (rank r) (rank s)).imp_right fun h' => h'.trans_lt h

theorem tweetyModel_cons {φ ψ : Formula Atom} : tweetyModel.Cons φ ψ ↔
    ∀ v : Atom → Bool, (φ.eval v = true ∧ ∀ w, φ.eval w = true → ¬ rank w < rank v) →
      ψ.eval v = true := Iff.rfl

/-- The model satisfies the three assertions. -/
theorem tweetyModel_tweety : ∀ φ ψ, Tweety φ ψ → tweetyModel.Cons φ ψ := by
  -- a bird that flies, and a penguin that is a bird and does not fly
  let v₀ : Atom → Bool := fun a => match a with | .bird => true | .fly => true | .penguin => false
  let v₁ : Atom → Bool := fun a => match a with | .bird => true | .fly => false | .penguin => true
  rintro _ _ (_ | _ | _) <;> rw [tweetyModel_cons] <;> rintro v ⟨hv, hmin⟩
  · have := hmin v₁ rfl
    simp only [Formula.eval] at hv ⊢
    cases hb : v .bird <;> cases hf : v .fly <;> simp_all [rank, v₁]
  · have := hmin v₀ rfl
    simp only [Formula.eval] at hv ⊢
    cases hp : v .penguin <;> cases hf : v .fly <;> simp_all [rank, v₀]
  · have := hmin v₁ rfl
    change (!v .fly || false) = true
    simp only [Formula.eval] at hv
    cases hb : v .bird <;> cases hf : v .fly <;> simp_all [rank, v₁]

/-- It does not follow that penguins which are birds fly, and not that penguins are absurd. -/
example : ¬ Derivable L Tweety (L.and p b) f ∧ ¬ Derivable L Tweety p L.bot := by
  have key : ¬ tweetyModel.Cons p L.bot := fun h => by
    let v₁ : Atom → Bool := fun a =>
      match a with | .bird => true | .fly => false | .penguin => true
    refine L.not_sat_bot v₁ (tweetyModel_cons.mp h v₁ ⟨rfl, fun w (hw : w .penguin = true) => ?_⟩)
    cases hb : w .bird <;> cases hf : w .fly <;> simp [rank, v₁, hw, hb, hf]
  have hbot : ¬ Derivable L Tweety p L.bot := fun h =>
    key (h.least tweetyModel.isPreferential tweetyModel_tweety)
  refine ⟨fun h => hbot ?_, hbot⟩
  have hP : IsPreferential L (Derivable L Tweety) := Derivable.isPreferential
  refine hP.cut (hP.right_weakening (fun w hw => ?_)
    (hP.and h (.cautious (.base .penguin_bird) (.base .penguin_not_fly)))) (.base .penguin_bird)
  simp only [sat_and, sat_neg] at hw
  exact absurd hw.1 hw.2

/-! ### Default theories -/

/-- `: p / p` and `: ¬p / ¬p`. The worlds are the truth values of `p`. -/
def coin : List (Default (Finset Bool)) := [.normal Finset.univ {true}, .normal Finset.univ {false}]

/-- Two extensions, one with `p` and one with `¬p`. -/
example : extensionModels (finsets Bool) [] coin = {{true}, {false}} := by decide +kernel

/-- The three atoms of the Nixon diamond: quaker, republican, pacifist. -/
abbrev q : Formula (Fin 3) := .atom 0
/-- Republican. -/
abbrev r : Formula (Fin 3) := .atom 1
/-- Pacifist. -/
abbrev pac : Formula (Fin 3) := .atom 2
/-- Propositional logic over three atoms. -/
abbrev L₃ := Formula.classical (Fin 3)

/-- Quakers are normally pacifists, republicans normally are not. -/
def nixonDefaults : List (Default (Formula (Fin 3))) := [.normal q pac, .normal r (L₃.neg pac)]

/-- Nixon is a quaker and a republican. -/
def nixon : DefaultTheory (Formula (Fin 3)) := .ofList [q, r] nixonDefaults

/-- The Nixon diamond has exactly two extensions: Nixon is a pacifist, or he is not. -/
theorem nixon_isExtension {E : Set (Formula (Fin 3))} :
    nixon.IsExtension L₃ E ↔ E = L₃.Cn {q, r, pac} ∨ E = L₃.Cn {q, r, L₃.neg pac} := by
  have hfacts : nixon.facts = {q, r} := by ext; simp [nixon, DefaultTheory.ofList]
  have hdef : ∀ d, d ∈ nixon.defaults ↔ d = .normal q pac ∨ d = .normal r (L₃.neg pac) := by
    simp [nixon, DefaultTheory.ofList, nixonDefaults]
  -- a valuation in which `φ` is false shows that it does not follow
  have hnot : ∀ {X : Set (Formula (Fin 3))} {φ} (v : Fin 3 → Bool), (∀ ψ ∈ X, ψ.eval v = true) →
      φ.eval v = false → φ ∉ L₃.Cn X := fun v hX hφ h => by
    have : _ = true := h v hX
    rw [hφ] at this
    cases this
  constructor
  · intro hE
    have hq : q ∈ E := hE.closed.facts_subset (by simp [hfacts])
    have hr : r ∈ E := hE.closed.facts_subset (by simp [hfacts])
    have hgen : ∀ X, L₃.IsTheory X → {q, r} ⊆ X →
        (L₃.neg pac ∉ E → pac ∈ X) → (L₃.neg (L₃.neg pac) ∉ E → L₃.neg pac ∈ X) → E ⊆ X := by
      refine fun X hX hf h₁ h₂ => (DefaultTheory.isExtension_iff.mp hE).2 X
        ⟨hfacts ▸ hf, hX, fun d hd _ hj => ?_⟩
      rcases (hdef d).mp hd with rfl | rfl
      · exact h₁ (hj _ (List.mem_singleton.mpr rfl))
      · exact h₂ (hj _ (List.mem_singleton.mpr rfl))
    by_cases hn : L₃.neg pac ∈ E
    · refine .inr ((hgen _ isTheory_Cn (.trans ?_ subset_Cn) (absurd hn) fun _ =>
        subset_Cn (by simp)).antisymm (hE.closed.isTheory.Cn_subset ?_))
      · simp [Set.insert_subset_iff]
      · simp [Set.insert_subset_iff, hq, hr, hn]
    · have hp : pac ∈ E := hE.closed.apply (.normal q pac) ((hdef _).mpr (.inl rfl)) hq
        fun β hβ => List.mem_singleton.mp hβ ▸ hn
      refine .inl ((hgen _ isTheory_Cn (.trans ?_ subset_Cn) (fun _ => subset_Cn (by simp))
        fun h => absurd (hE.closed.isTheory fun w hw => ?_) h).antisymm
          (hE.closed.isTheory.Cn_subset ?_))
      · simp [Set.insert_subset_iff]
      · simpa using hw _ hp
      · simp [Set.insert_subset_iff, hq, hr, hp]
  · have hsub : ∀ {φ}, {q, r} ⊆ L₃.Cn {q, r, φ} := fun {φ} =>
      .trans (by simp [Set.insert_subset_iff]) subset_Cn
    rintro (rfl | rfl)
    · refine DefaultTheory.isExtension_iff.mpr ⟨⟨hfacts ▸ hsub, isTheory_Cn, fun d hd _ hj => ?_⟩,
        fun X hX => ?_⟩
      · rcases (hdef d).mp hd with rfl | rfl
        · exact subset_Cn (by simp [Default.normal])
        · refine absurd (isTheory_Cn fun w hw => ?_) (hj _ (List.mem_singleton.mpr rfl))
          simpa using hw pac (subset_Cn (by simp))
      · have hf := hfacts ▸ hX.facts_subset
        refine hX.isTheory.Cn_subset (Set.insert_subset (hf (by simp))
          (Set.insert_subset (hf (by simp)) (Set.singleton_subset_iff.mpr ?_)))
        refine hX.apply (.normal q pac) ((hdef _).mpr (.inl rfl)) (hf (.inl rfl)) fun β hβ => ?_
        rw [List.mem_singleton.mp hβ]
        exact hnot (fun _ => true) (by simp [Formula.eval]) rfl
    · refine DefaultTheory.isExtension_iff.mpr ⟨⟨hfacts ▸ hsub, isTheory_Cn, fun d hd _ hj => ?_⟩,
        fun X hX => ?_⟩
      · rcases (hdef d).mp hd with rfl | rfl
        · exact absurd (subset_Cn (by simp)) (hj _ (List.mem_singleton.mpr rfl))
        · exact subset_Cn (by simp [Default.normal])
      · have hf := hfacts ▸ hX.facts_subset
        refine hX.isTheory.Cn_subset (Set.insert_subset (hf (by simp))
          (Set.insert_subset (hf (by simp)) (Set.singleton_subset_iff.mpr ?_)))
        refine hX.apply (.normal r (L₃.neg pac)) ((hdef _).mpr (.inr rfl)) (hf (.inr rfl))
          fun β hβ => ?_
        rw [List.mem_singleton.mp hβ]
        exact hnot ![true, true, false] (by
          simp [Formula.eval, Semantics.neg, Formula.classical]) (by decide)

/-- The two are different. -/
example : L₃.Cn {q, r, pac} ≠ L₃.Cn {q, r, L₃.neg pac} := fun h => by
  have : pac ∈ L₃.Cn {q, r, L₃.neg pac} := h ▸ subset_Cn (by simp)
  have hv : ∀ ψ ∈ ({q, r, L₃.neg pac} : Set (Formula (Fin 3))),
      ψ.eval ![true, true, false] = true := by
    simp [Formula.eval, Semantics.neg, Formula.classical]
  have : pac.eval ![true, true, false] = true := this _ hv
  exact absurd this (by decide)

/-- The default `: p / ¬p` defeats itself: no extension, in any language, if
`¬p` is not a theorem. -/
theorem no_extension {U F : Type*} {S : Semantics U F} {φ : F} (hφ : S.neg φ ∉ S.Cn ∅)
    (E : Set F) : ¬ (⟨∅, {⟨S.top, [φ], S.neg φ⟩}⟩ : DefaultTheory F).IsExtension S E := by
  intro hE
  have htop : S.top ∈ E := hE.closed.isTheory fun _ _ => sat_top
  by_cases hn : S.neg φ ∈ E
  · -- the default does not apply, and nothing else gives `¬φ`
    refine hφ ((DefaultTheory.isExtension_iff.mp hE).2 (S.Cn ∅)
      ⟨Set.empty_subset _, isTheory_Cn, ?_⟩ hn)
    rintro d rfl _ hj
    exact absurd hn (hj φ (List.mem_singleton.mpr rfl))
  · refine hn (hE.closed.apply _ rfl htop fun β hβ => ?_)
    rw [List.mem_singleton.mp hβ]
    exact hn

example : extensionModels (finsets Bool) [] [⟨Finset.univ, [{true}], {false}⟩] = ∅ := by
  decide +kernel

/-- Four kinds of individual: flying bird, bird that does not fly, penguin that is a bird and does
not fly, and no bird. -/
abbrev Kind := Fin 4

/-- Birds. -/
abbrev bird : Finset Kind := {0, 1, 2}
/-- Penguins. -/
abbrev penguin : Finset Kind := {2}
/-- Flying things. -/
abbrev flies : Finset Kind := {0}

/-- "Birds fly" and "penguins do not fly" as normal defaults. -/
def birds : List (Default (Finset Kind)) := [.normal bird flies, .normal penguin fliesᶜ]

/-- Tweety is a bird, and flies. -/
example : extensionModels (finsets Kind) [bird] birds = {{0}} := by decide +kernel

/-- Tweety is a penguin, and does not fly: what is known already excludes that it flies. -/
example : extensionModels (finsets Kind) [penguin] birds = {{2}} := by decide +kernel

/-- Facts are not dropped when the defaults conflict: a bird that does not fly. -/
example : extensionModels (finsets Kind) [bird, fliesᶜ] birds = {{1, 2}} := by decide +kernel

/-- Now penguins that fly are possible (`4`). With normal defaults both conclusions are possible. If
the first default is blocked for penguins, only the more specific one applies. -/
example :
    let penguin : Finset (Fin 5) := {2, 4}
    let flies : Finset (Fin 5) := {0, 4}
    let bird : Finset (Fin 5) := {0, 1, 2, 4}
    extensionModels (finsets (Fin 5)) [penguin]
      [.normal bird flies, .normal penguin fliesᶜ] = {{2}, {4}} ∧
    extensionModels (finsets (Fin 5)) [penguin]
      [⟨bird, [flies ∩ penguinᶜ], flies⟩, .normal penguin fliesᶜ] = {{2}} := by decide +kernel

/-- Defaults can be chained: the conclusion of one is the prerequisite of the next. -/
example : extensionModels (finsets (Fin 4)) [{0, 1, 2}]
    [.normal {0, 1} {0}, .normal {0, 1, 2} {0, 1}] = {{0}} := by decide +kernel

/-- Each justification is tested on its own. `p` and `¬p` are both consistent with the empty
theory, though not together. -/
example : extensionModels (finsets Bool) [] [⟨Finset.univ, [{true}, {false}], Finset.univ⟩] =
    {Finset.univ} := by decide +kernel

/-- A normal theory with infinitely many defaults, `: pₙ / pₙ` for every `n`, has an extension. -/
example : ∃ E, (⟨∅, Set.range fun n : ℕ => .normal (Formula.classical ℕ).top (.atom n)⟩ :
    DefaultTheory (Formula ℕ)).IsExtension (Formula.classical ℕ) E :=
  DefaultTheory.IsNormal.exists_isExtension (by rintro _ ⟨n, rfl⟩; rfl) Formula.compact_classical

end NonmonotonicLogicTest.Examples
