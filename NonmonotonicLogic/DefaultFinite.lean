/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import NonmonotonicLogic.Default

/-!
# Computing the extensions of a finite default theory

With finitely many worlds a theory is given by the set of its models. For a finite list of facts and
a finite list of defaults the extensions can then be computed: `extensionModels` lists the sets of
models of the extensions. `mem_extensionModels` and `isExtension_iff_mem` prove the list correct.

The computation tries all sets of worlds. It is meant for small examples.
-/

@[expose] public section

namespace NonmonotonicLogic

variable {U F : Type*} [Fintype U] [DecidableEq U] (S : Semantics U F)
  [∀ w φ, Decidable (S.sat w φ)] (facts : List F) (defaults : List (Default F))

/-- The default theory with the listed facts and defaults. -/
def DefaultTheory.ofList (facts : List F) (defaults : List (Default F)) : DefaultTheory F :=
  ⟨{φ | φ ∈ facts}, {d | d ∈ defaults}⟩

/-- The default applies when the models of the beliefs so far are `V` and justifications are tested
against `C`: its prerequisite is true in all of `V`, and each justification in some world of
`C`. -/
def Default.Applies (C V : Finset U) (d : Default F) : Prop :=
  (∀ w ∈ V, S.sat w d.prerequisite) ∧ ∀ β ∈ d.justifications, ∃ w ∈ C, S.sat w β

instance (C V : Finset U) (d : Default F) : Decidable (d.Applies S C V) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The models of the facts. -/
def factModels : Finset U := {w | ∀ φ ∈ facts, S.sat w φ}

/-- One step: keep the worlds in which the conclusions of all defaults that apply are true. -/
def shrink (C V : Finset U) : Finset U :=
  {w ∈ V | ∀ d ∈ defaults, d.Applies S C V → S.sat w d.consequent}

/-- The models of `Γ(E)`, where `C` is the set of models of `E`. -/
def gammaModels (C : Finset U) : Finset U :=
  (shrink S defaults C)^[Fintype.card U] (factModels S facts)

/-- The sets of models of the extensions. -/
def extensionModels : Finset (Finset U) := {C | gammaModels S facts defaults C = C}

variable {S facts defaults} {C V : Finset U}

theorem shrink_subset : shrink S defaults C V ⊆ V := Finset.filter_subset _ _

omit [DecidableEq U] in
theorem mem_factModels {w : U} : w ∈ factModels S facts ↔ ∀ φ ∈ facts, S.sat w φ := by
  simp [factModels]

/-- After as many steps as there are worlds nothing changes any more. -/
theorem shrink_gammaModels :
    shrink S defaults C (gammaModels S facts defaults C) = gammaModels S facts defaults C := by
  set f := shrink S defaults C with hf
  set V₀ := factModels S facts
  have key : ∀ n, f (f^[n] V₀) = f^[n] V₀ ∨ (f^[n] V₀).card + n ≤ Fintype.card U := fun n => by
    induction n with
    | zero => exact .inr (Finset.card_le_univ _)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h
      · exact .inl (by rw [h, h])
      · by_cases he : f (f^[n] V₀) = f^[n] V₀
        · exact .inl (by rw [he, he])
        · have := Finset.card_lt_card (shrink_subset.ssubset_of_ne he)
          exact .inr (by lia)
  refine (key (Fintype.card U)).elim id fun h => ?_
  have h0 : f^[Fintype.card U] V₀ = ∅ := Finset.card_eq_zero.mp (by lia)
  change f (f^[Fintype.card U] V₀) = f^[Fintype.card U] V₀
  rw [h0]
  exact Finset.subset_empty.mp shrink_subset

omit [Fintype U] [DecidableEq U] in
theorem justified_iff {d : Default F} :
    d.Justified S (S.theoryOf C) ↔ ∀ β ∈ d.justifications, ∃ w ∈ C, S.sat w β := by
  simp [Default.Justified, Semantics.theoryOf]

/-- The computation gives the models of `Γ(E)`. -/
theorem theoryOf_gammaModels :
    S.theoryOf (gammaModels S facts defaults C) =
      (DefaultTheory.ofList facts defaults).gamma S (S.theoryOf C) := by
  refine subset_antisymm (Set.subset_sInter fun X hX => ?_) (DefaultTheory.Closed.gamma_subset ?_)
  · -- the models of `X` survive every step
    have key : ∀ n, S.modelsOf X ⊆ ((shrink S defaults C)^[n] (factModels S facts) : Finset U) := by
      intro n
      induction n with
      | zero => exact fun w hw => mem_factModels.mpr fun φ hφ => hw φ (hX.facts_subset hφ)
      | succ n ih =>
        intro w hw
        rw [Function.iterate_succ_apply']
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨ih hw, fun d hd ha => ?_⟩)
        exact hw _ (hX.apply d hd (hX.isTheory fun v hv => ha.1 v (ih hv)) (justified_iff.mpr ha.2))
    exact fun φ hφ => hX.isTheory fun w hw => hφ w (key _ hw)
  · refine ⟨fun φ hφ w hw => ?_, Semantics.isTheory_theoryOf _, fun d hd hp hj w hw => ?_⟩
    · have hsub : ∀ n, (shrink S defaults C)^[n] (factModels S facts) ⊆ factModels S facts := by
        intro n
        induction n with
        | zero => exact subset_rfl
        | succ n ih => rw [Function.iterate_succ_apply']; exact shrink_subset.trans ih
      exact mem_factModels.mp (hsub _ hw) φ hφ
    · rw [← shrink_gammaModels] at hw
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2 d hd ⟨hp, justified_iff.mp hj⟩

/-- The computed set of worlds is determined by its theory. -/
theorem modelsOf_theoryOf_gammaModels :
    S.modelsOf (S.theoryOf (gammaModels S facts defaults C)) = gammaModels S facts defaults C := by
  refine subset_antisymm (fun w hw => ?_) fun w hw φ hφ => hφ w hw
  have key : ∀ n, S.modelsOf (S.theoryOf ((shrink S defaults C)^[n] (factModels S facts) :
      Finset U)) ⊆ ((shrink S defaults C)^[n] (factModels S facts) : Finset U) := by
    intro n
    induction n with
    | zero => exact fun w hw => mem_factModels.mpr fun φ hφ => hw φ fun v hv =>
        mem_factModels.mp hv φ hφ
    | succ n ih =>
      intro w hw
      rw [Function.iterate_succ_apply'] at hw ⊢
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨ih (Semantics.modelsOf_anti (Semantics.theoryOf_anti ?_) hw), fun d hd ha => ?_⟩)
      · exact Finset.coe_subset.mpr shrink_subset
      · exact hw _ fun v hv => (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2 d hd ha
  exact key _ hw

/-- Every computed set of worlds gives an extension. -/
theorem isExtension_of_mem (h : C ∈ extensionModels S facts defaults) :
    (DefaultTheory.ofList facts defaults).IsExtension S (S.theoryOf C) := by
  have h : gammaModels S facts defaults C = C := (Finset.mem_filter.mp h).2
  rw [DefaultTheory.IsExtension, ← theoryOf_gammaModels, h]

/-- The computation is correct and complete: `E` is an extension if and only if it is the theory of
a computed set of worlds. There is only one such set, so that no extension is listed twice. -/
theorem isExtension_iff_mem {E : Set F} :
    (DefaultTheory.ofList facts defaults).IsExtension S E ↔
      ∃! C ∈ extensionModels S facts defaults, S.theoryOf C = E := by
  classical
  constructor
  · intro hE
    let C : Finset U := (S.modelsOf E).toFinset
    have hC : (C : Set U) = S.modelsOf E := Set.coe_toFinset _
    have hCE : S.theoryOf C = E := by rw [hC]; exact hE.closed.isTheory.Cn_eq
    have hmem : C ∈ extensionModels S facts defaults := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.coe_injective ?_⟩
      have : S.theoryOf (gammaModels S facts defaults C) = E := by
        rw [theoryOf_gammaModels, hCE]; exact hE
      rw [← modelsOf_theoryOf_gammaModels, this, hC]
    refine ⟨C, ⟨hmem, hCE⟩, fun C' ⟨hC', hE'⟩ => Finset.coe_injective ?_⟩
    have h' : gammaModels S facts defaults C' = C' := (Finset.mem_filter.mp hC').2
    rw [hC, ← hE', ← h']
    exact modelsOf_theoryOf_gammaModels.symm
  · rintro ⟨C, ⟨hC, rfl⟩, -⟩
    exact isExtension_of_mem hC

/-- The extensions correspond to the computed sets of worlds one to one. -/
theorem bijOn_theoryOf :
    Set.BijOn (fun C : Finset U => S.theoryOf (C : Set U)) (extensionModels S facts defaults)
      {E | (DefaultTheory.ofList facts defaults).IsExtension S E} :=
  ⟨fun _ hC => isExtension_of_mem hC,
    fun _ hC _ hC' h => (isExtension_iff_mem.mp (isExtension_of_mem hC)).unique ⟨hC, rfl⟩
      ⟨hC', h.symm⟩,
    fun _ hE => (isExtension_iff_mem.mp hE).exists⟩

end NonmonotonicLogic
