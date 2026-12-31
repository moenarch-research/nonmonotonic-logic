/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import NonmonotonicLogic.Models

/-!
# The representation theorems

If the underlying logic is compact, then the consequence relations of the models of
`NonmonotonicLogic.Models` are exactly those that satisfy the corresponding rules:

* `isCumulative_iff`: cumulative relations and cumulative models;
* `isCumulativeLoop_iff`: relations with Loop and cumulative models ordered by a strict partial
  order;
* `isPreferential_iff`: preferential relations and preferential models;
* `isRational_iff`: rational relations and ranked models.

The first three are due to Kraus, Lehmann and Magidor, the last one to Lehmann and Magidor.

The proofs use the *normal* worlds for `α`, those in which every consequence of `α` is true. By
compactness `β` is a consequence of `α` if and only if it is true in all normal worlds for `α`. The
states of the models are the consistent formulas, labelled with their normal worlds, or the pairs of
a formula and a normal world for it. Kraus, Lehmann and Magidor use classes of formulas that are
consequences of each other in the first two cases. We take the formulas themselves, and only those
from which `⊥` does not follow, because a label has to be nonempty.

Each theorem says that there is a model with states in the universe of the formulas, or in that of
the pairs. In the other direction the rules hold for models with states in any universe, by the
theorems of `NonmonotonicLogic.Models`.

## References

* S. Kraus, D. Lehmann, M. Magidor, *Nonmonotonic reasoning, preferential models and cumulative
  logics*, Artificial Intelligence 44 (1990)
* D. Lehmann, M. Magidor, *What does a conditional knowledge base entail?*, Artificial Intelligence
  55 (1992)
-/

@[expose] public section

namespace NonmonotonicLogic

open Relation

universe u v

variable {U : Type u} {F : Type v} {S : Semantics U F} {R : F → F → Prop} {α β γ δ : F}

/-! ### Normal worlds -/

variable (S R) in
/-- The normal worlds for `α`: those in which every consequence of `α` is true. -/
def normal (α : F) : Set U := {w | ∀ β, R α β → S.sat w β}

namespace IsCumulative

variable (h : IsCumulative S R)
include h

theorem sat_of_mem_normal {w : U} (hw : w ∈ normal S R α) : S.sat w α := hw α (h.refl α)

/-- The consequences of `α` are closed under classical consequence from finitely many formulas. -/
theorem of_finite {Y : Set F} (hfin : Y.Finite) :
    ∀ {β}, (∀ γ ∈ Y, R α γ) → β ∈ S.Cn Y → R α β := by
  induction Y, hfin using Set.Finite.induction_on with
  | empty => exact fun _ hβ => h.of_entails fun w _ => hβ w fun _ hφ => absurd hφ (by simp)
  | @insert γ Y _ _ ih =>
    intro β hY hβ
    refine h.mp (ih (fun δ hδ => hY δ (.inr hδ)) fun w hw => ?_) (hY γ (.inl rfl))
    refine (S.sat_imp w γ β).mpr fun hγ => hβ w ?_
    rintro φ (rfl | hφ)
    exacts [hγ, hw φ hφ]

/-- In a compact logic, `β` is a consequence of `α` if and only if it is true in all normal worlds
for `α`. -/
theorem iff_normal (hS : S.Compact) : R α β ↔ ∀ w ∈ normal S R α, S.sat w β := by
  refine ⟨fun hβ w hw => hw β hβ, fun hβ => ?_⟩
  obtain ⟨Y, hY, hfin, hβY⟩ := hS {γ | R α γ} β hβ
  exact h.of_finite hfin hY hβY

/-- A formula that does not lead to a contradiction has a normal world. -/
theorem normal_nonempty (hS : S.Compact) (hα : ¬ R α S.bot) : (normal S R α).Nonempty := by
  by_contra hn
  exact hα ((h.iff_normal hS).mpr fun w hw => absurd ⟨w, hw⟩ hn)

/-! ### Cumulative relations -/

/-- The construction that serves for the first two theorems. The states are the consistent formulas.
The relation must put `α` below every `β` with `β |~ α` but not `α |~ β`, and nothing with the
consequence `α` below a formula that is equivalent to `α`. -/
theorem exists_model (hS : S.Compact) (prec : F → F → Prop)
    (hprec : ∀ {α β}, R β α → ¬ R α β → prec α β)
    (hnot : ∀ {α β γ}, R α β → R β α → R γ α → ¬ prec γ β) :
    ∃ M : CumulativeModel.{v} S, M.Cons = R ∧
      ∃ f : M.State → F, ∀ s t, M.prec s t ↔ prec (f s) (f t) := by
  -- the states in which `α` holds
  have hholds : ∀ β α, (∀ w ∈ normal S R β, S.sat w α) ↔ R β α := fun β α =>
    (h.iff_normal hS).symm
  have hcons : ∀ {α β}, R β α → ¬ R β S.bot → ¬ R α S.bot := fun hβα hβ hα =>
    hβ (h.bot_of hβα hα)
  let State := {α : F // ¬ R α S.bot}
  let pr : State → State → Prop := fun s t => prec s.1 t.1
  -- those that are equivalent to `α` are minimal
  have hmin : ∀ {α} {s : State}, R s.1 α → R α s.1 →
      IsMinimalIn pr {t : State | ∀ w ∈ normal S R t.1, S.sat w α} s := fun h₁ h₂ =>
    ⟨(hholds _ _).mpr h₁, fun t ht => hnot h₂ h₁ ((hholds _ _).mp ht)⟩
  refine ⟨⟨State, fun s => normal S R s.1, fun s => h.normal_nonempty hS s.2, pr, ?_⟩, ?_,
    Subtype.val, fun _ _ => Iff.rfl⟩
  · intro α s hs
    have hsα : R s.1 α := (hholds _ _).mp hs
    by_cases hαs : R α s.1
    · exact .inl (hmin hsα hαs)
    · exact .inr ⟨⟨α, hcons hsα s.2⟩, hmin (h.refl α) (h.refl α), hprec hsα hαs⟩
  · funext α β
    refine propext ⟨fun hM => ?_, fun hαβ s hs => ?_⟩
    · by_cases hα : R α S.bot
      · exact h.of_bot hα β
      · exact (hholds _ _).mp (hM ⟨α, hα⟩ (hmin (h.refl α) (h.refl α)))
    · have hsα : R s.1 α := (hholds _ _).mp hs.1
      have hαs : R α s.1 := by
        by_contra hn
        exact hs.2 ⟨α, hcons hsα s.2⟩ (hmin (h.refl α) (h.refl α)).1 (hprec hsα hn)
      exact (hholds _ _).mpr (h.equivalence hαs hsα hαβ)

end IsCumulative

/-- The representation theorem for system **C**. -/
theorem isCumulative_iff (hS : S.Compact) :
    IsCumulative S R ↔ ∃ M : CumulativeModel.{v} S, M.Cons = R := by
  refine ⟨fun h => ?_, fun ⟨M, hM⟩ => hM ▸ M.isCumulative⟩
  obtain ⟨M, hM, -⟩ := h.exists_model hS
    (fun α β => (∃ α', R α α' ∧ R α' α ∧ R β α') ∧ ¬ (R α β ∧ R β α))
    (fun {α β} hβα hαβ => ⟨⟨α, h.refl α, h.refl α, hβα⟩, fun hn => hαβ hn.1⟩)
    (fun {α β γ} hαβ hβα hγα ⟨⟨γ', hγγ', hγ'γ, hβγ'⟩, hn⟩ => by
      have hαγ' : R α γ' := h.equivalence hβα hαβ hβγ'
      have hαγ : R α γ := h.equivalence (h.equivalence hγγ' hγ'γ hγα) hαγ' hγ'γ
      exact hn ⟨h.equivalence hαγ hγα hαβ, h.equivalence hαβ hβα hαγ⟩)
  exact ⟨M, hM⟩

/-- The representation theorem for system **CL**. -/
theorem isCumulativeLoop_iff (hS : S.Compact) :
    IsCumulativeLoop S R ↔ ∃ M : CumulativeModel.{v} S, M.IsOrdered ∧ M.Cons = R := by
  refine ⟨fun h => ?_, fun ⟨M, ho, hM⟩ => hM ▸ ho.isCumulativeLoop⟩
  obtain ⟨M, hM, f, hf⟩ := h.toIsCumulative.exists_model hS
    (fun α β => ReflTransGen R β α ∧ ¬ ReflTransGen R α β)
    (fun hβα hαβ => ⟨.single hβα, fun hn => hαβ (h.loop hn hβα)⟩)
    (fun {α β γ} hαβ _ hγα hn => hn.2 ((ReflTransGen.single hγα).tail hαβ))
  refine ⟨M, ⟨fun s hs => ?_, fun {r s t} hrs hst => ?_⟩, hM⟩
  · rw [hf] at hs
    exact hs.2 hs.1
  · rw [hf] at hrs hst ⊢
    exact ⟨hst.1.trans hrs.1, fun hn => hrs.2 (hn.trans hst.1)⟩

/-! ### Preferential relations -/

namespace IsPreferential

variable (h : IsPreferential S R)
include h

/-- What is a consequence of `γ` is true in the normal worlds for `β` in which `γ` is true, provided
that `β` is at least as normal as `γ`. -/
theorem sat_of_mem_normal_of_or {w : U} (hβ : R (S.or β γ) β) (hw : w ∈ normal S R β)
    (hγ : S.sat w γ) (hγδ : R γ δ) : S.sat w δ := by
  have h1 : R β (S.imp γ δ) :=
    h.restrict hβ (fun w hw => Semantics.sat_or.mpr (.inl hw))
      (h.weaken (fun w hw => Semantics.sat_or.mpr (.inr hw)) hγδ)
  exact (S.sat_imp w γ δ).mp (hw _ h1) hγ

/-- If `α` is at least as normal as `β`, and `β` as `γ`, then the normal worlds for `α` in which `γ`
is true satisfy `β`. -/
theorem sat_middle {w : U} (h₁ : R (S.or α β) α) (h₂ : R (S.or β γ) β)
    (hw : w ∈ normal S R α) (hγ : S.sat w γ) : S.sat w β := by
  have h3 : R (S.or α (S.or β γ)) (S.imp (S.or β γ) β) :=
    h.weaken (fun w hw => Semantics.sat_or.mpr (.inr hw)) h₂
  have h4 := h.restrict (h.or_or h₁ h₂) (fun w hw => Semantics.sat_or.mpr (.inl hw)) h3
  exact (S.sat_imp w _ _).mp (hw _ h4) (Semantics.sat_or.mpr (.inr hγ))

/-- The preferential model of a preferential relation. The states are the pairs of a formula and a
normal world for it. -/
def model (hS : S.Compact) : PreferentialModel.{max u v} S where
  State := {p : F × U // p.2 ∈ normal S R p.1}
  label s := s.1.2
  prec s t := R (S.or s.1.1 t.1.1) s.1.1 ∧ ¬ S.sat s.1.2 t.1.1
  irrefl s hs := hs.2 (h.sat_of_mem_normal s.2)
  trans {r s t} hrs hst :=
    ⟨h.or_trans hrs.1 hst.1, fun ht => hrs.2 (h.sat_middle hrs.1 hst.1 r.2 ht)⟩
  smooth γ s hs := by
    obtain ⟨⟨β, m⟩, hm⟩ := s
    by_cases hβ : R (S.or β γ) β
    · refine .inl ⟨hs, fun t ht hts => hts.2 ?_⟩
      exact h.sat_middle hts.1 hβ t.2 ht
    · rw [h.iff_normal hS] at hβ
      push Not at hβ
      obtain ⟨n, hn, hnβ⟩ := hβ
      have hnγ : S.sat n γ := (Semantics.sat_or.mp (h.sat_of_mem_normal hn)).resolve_left hnβ
      refine .inr ⟨⟨(S.or β γ, n), hn⟩, ⟨hnγ, fun t ht hts =>
        hts.2 (Semantics.sat_or.mpr (.inr ht))⟩, ?_, hnβ⟩
      exact h.of_entails fun w hw => (Semantics.sat_or.mp hw).elim id
        fun hw => Semantics.sat_or.mpr (.inl hw)

theorem model_cons (hS : S.Compact) : (h.model hS).Cons = R := by
  funext γ δ
  refine propext ⟨fun hM => (h.iff_normal hS).mpr fun n hn => ?_, fun hγδ s hs => ?_⟩
  · exact hM ⟨(γ, n), hn⟩ ⟨h.sat_of_mem_normal hn, fun t ht hts => hts.2 ht⟩
  · obtain ⟨⟨β, m⟩, hm⟩ := s
    refine h.sat_of_mem_normal_of_or ?_ hm hs.1 hγδ
    by_contra hβ
    rw [h.iff_normal hS] at hβ
    push Not at hβ
    obtain ⟨n, hn, hnβ⟩ := hβ
    refine hs.2 ⟨(S.or β γ, n), hn⟩
      ((Semantics.sat_or.mp (h.sat_of_mem_normal hn)).resolve_left hnβ) ⟨?_, hnβ⟩
    exact h.of_entails fun w hw => (Semantics.sat_or.mp hw).elim id
      fun hw => Semantics.sat_or.mpr (.inl hw)

end IsPreferential

/-- The representation theorem for system **P**. -/
theorem isPreferential_iff (hS : S.Compact) :
    IsPreferential S R ↔ ∃ M : PreferentialModel.{max u v} S, M.Cons = R :=
  ⟨fun h => ⟨h.model hS, h.model_cons hS⟩, fun ⟨M, hM⟩ => hM ▸ M.isPreferential⟩

/-! ### Rational relations -/

namespace IsRational

variable (h : IsRational S R)
include h

/-- If both `¬α` and `¬β` follow from `α ∨ β`, then `α` is absurd. -/
theorem bot_of_less (h₁ : R (S.or α β) (S.neg β)) (h₂ : R (S.or α β) (S.neg α)) : R α S.bot := by
  have h3 : R (S.or α β) S.bot := h.right_weakening (fun w hw => by
    simp only [Semantics.sat_and, Semantics.sat_or, Semantics.sat_neg] at hw
    tauto) (h.and (h.refl _) (h.and h₁ h₂))
  exact h.restrict (h.of_bot h3 α) (fun w hw => Semantics.sat_or.mpr (.inl hw)) h3

/-- `¬β` follows from `α ∨ β` says that `α` is strictly more normal than `β`. This relation is
modular. -/
theorem less_or_less (hαβ : R (S.or α β) (S.neg β)) :
    R (S.or α γ) (S.neg γ) ∨ R (S.or γ β) (S.neg β) := by
  by_contra! hn
  let δ := S.or α (S.or γ β)
  have h1 : R δ (S.neg β) := by
    refine h.right_weakening (fun w hw => ?_)
      (h.weaken (α := S.or α β) (δ := δ) (fun w hw => ?_) hαβ)
    · simp only [Semantics.sat_or, Semantics.sat_neg, S.sat_imp] at hw ⊢
      tauto
    · simp only [δ, Semantics.sat_or] at hw ⊢
      tauto
  by_cases h2 : R δ (S.neg (S.or γ β))
  · refine hn.1 (h.restrict (α := δ) ?_ (fun w hw => ?_) ?_)
    · refine h.right_weakening (fun w hw => ?_) (h.and (h.refl δ) h2)
      simp only [δ, Semantics.sat_and, Semantics.sat_or, Semantics.sat_neg] at hw ⊢
      tauto
    · simp only [δ, Semantics.sat_or] at hw ⊢
      tauto
    · refine h.right_weakening (fun w hw => ?_) h2
      simp only [Semantics.sat_or, Semantics.sat_neg] at hw ⊢
      tauto
  · refine hn.2 (h.left_equiv (fun w hw => (Semantics.sat_and.mp hw).2)
      (fun w hw => Semantics.sat_and.mpr ⟨Semantics.sat_or.mpr (.inr hw), hw⟩) (h.rational h1 h2))

/-- If `γ` is not strictly more normal than `β`, then the consequences of `γ` are true in all normal
worlds for `β` in which `γ` is true. -/
theorem sat_of_mem_normal_of_not_less {w : U} (hβ : ¬ R (S.or γ β) (S.neg β))
    (hw : w ∈ normal S R β) (hγ : S.sat w γ) (hγδ : R γ δ) : S.sat w δ := by
  have h1 : R (S.or γ β) (S.imp γ δ) := h.weaken (fun w hw => Semantics.sat_or.mpr (.inl hw)) hγδ
  have h2 : R β (S.imp γ δ) := h.left_equiv (fun w hw => (Semantics.sat_and.mp hw).2)
    (fun w hw => Semantics.sat_and.mpr ⟨Semantics.sat_or.mpr (.inr hw), hw⟩) (h.rational h1 hβ)
  exact (S.sat_imp w γ δ).mp (hw _ h2) hγ

/-- No formula that is true in a normal world for `β` is strictly less normal than `β`. -/
theorem not_less_of_mem_normal {w : U} (hw : w ∈ normal S R β) (hγ : S.sat w γ) :
    ¬ R (S.or β γ) (S.neg γ) := by
  intro hn
  have h1 : R (S.or β γ) β := h.right_weakening (fun w hw => by
    simp only [Semantics.sat_and, Semantics.sat_or, Semantics.sat_neg] at hw
    tauto) (h.and (h.refl _) hn)
  exact Semantics.sat_neg.mp
    (hw _ (h.restrict h1 (fun w hw => Semantics.sat_or.mpr (.inl hw)) hn)) hγ

omit h in
theorem not_bot_of_mem_normal {w : U} (hw : w ∈ normal S R β) : ¬ R β S.bot :=
  fun hn => S.not_sat_bot w (hw _ hn)

/-- If `γ` is true in a normal world for `β`, then `γ` is consistent. -/
theorem normal_nonempty_of_sat (hS : S.Compact) {w : U} (hw : w ∈ normal S R β)
    (hγ : S.sat w γ) : (normal S R γ).Nonempty := by
  refine h.normal_nonempty hS fun hn => ?_
  refine h.not_less_of_mem_normal hw hγ (h.right_weakening (fun w hw => ?_)
    (h.weaken (δ := S.or β γ) (fun w hw => Semantics.sat_or.mpr (.inr hw)) hn))
  exact hw

/-- The ranked model of a rational relation. The states are the pairs of a formula and a normal
world for it, ordered by how normal the formula is. -/
def model (hS : S.Compact) : PreferentialModel.{max u v} S where
  State := {p : F × U // p.2 ∈ normal S R p.1}
  label s := s.1.2
  prec s t := R (S.or s.1.1 t.1.1) (S.neg t.1.1)
  irrefl s hs := not_bot_of_mem_normal s.2 (h.bot_of_less hs hs)
  trans {r s t} hrs hst := (h.less_or_less (γ := t.1.1) hrs).resolve_right fun hts =>
    not_bot_of_mem_normal s.2 (h.bot_of_less hst (h.left_equiv
      (fun w hw => by simp only [Semantics.sat_or] at hw ⊢; tauto)
      (fun w hw => by simp only [Semantics.sat_or] at hw ⊢; tauto) hts))
  smooth γ s hs := by
    obtain ⟨n, hn⟩ := h.normal_nonempty_of_sat hS s.2 hs
    have hmin := fun (t : {p : F × U // p.2 ∈ normal S R p.1}) (ht : S.sat t.1.2 γ) =>
      h.not_less_of_mem_normal t.2 ht
    by_cases hγ : R (S.or γ s.1.1) (S.neg s.1.1)
    · exact .inr ⟨⟨(γ, n), hn⟩, ⟨h.sat_of_mem_normal hn, hmin⟩, hγ⟩
    · exact .inl ⟨hs, fun t ht hts => (h.less_or_less hts).elim (hmin t ht) hγ⟩

/-- The model built for a rational relation is ranked. -/
theorem model_isRanked (hS : S.Compact) : (h.model hS).IsRanked := fun hrt => h.less_or_less hrt

theorem model_cons (hS : S.Compact) : (h.model hS).Cons = R := by
  funext γ δ
  refine propext ⟨fun hM => (h.iff_normal hS).mpr fun n hn => ?_, fun hγδ s hs => ?_⟩
  · exact hM ⟨(γ, n), hn⟩
      ⟨h.sat_of_mem_normal hn, fun t ht => h.not_less_of_mem_normal t.2 ht⟩
  · obtain ⟨n, hn⟩ := h.normal_nonempty_of_sat hS s.2 hs.1
    exact h.sat_of_mem_normal_of_not_less
      (hs.2 ⟨(γ, n), hn⟩ (h.sat_of_mem_normal hn)) s.2 hs.1 hγδ

end IsRational

/-- The representation theorem for system **R**. -/
theorem isRational_iff (hS : S.Compact) :
    IsRational S R ↔ ∃ M : PreferentialModel.{max u v} S, M.IsRanked ∧ M.Cons = R :=
  ⟨fun h => ⟨h.model hS, h.model_isRanked hS, h.model_cons hS⟩,
    fun ⟨_, hr, hM⟩ => hM ▸ hr.isRational⟩

/-! ### Derivations from a knowledge base -/

/-- The conditional assertions that can be derived from a set `K` of such assertions by the rules of
system **P**. -/
inductive Derivable (S : Semantics U F) (K : F → F → Prop) : F → F → Prop
  /-- An assertion of the knowledge base. -/
  | base {α β : F} : K α β → Derivable S K α β
  /-- Reflexivity. -/
  | refl (α : F) : Derivable S K α α
  /-- Left logical equivalence. -/
  | left_equiv {α β γ : F} :
    S.Entails α β → S.Entails β α → Derivable S K α γ → Derivable S K β γ
  /-- Right weakening. -/
  | right_weakening {α β γ : F} : S.Entails α β → Derivable S K γ α → Derivable S K γ β
  /-- Cut. -/
  | cut {α β γ : F} : Derivable S K (S.and α β) γ → Derivable S K α β → Derivable S K α γ
  /-- Cautious monotonicity. -/
  | cautious {α β γ : F} :
    Derivable S K α β → Derivable S K α γ → Derivable S K (S.and α β) γ
  /-- Or. -/
  | or {α β γ : F} : Derivable S K α γ → Derivable S K β γ → Derivable S K (S.or α β) γ

variable {K : F → F → Prop}

/-- What system P derives from a set of conditionals is a preferential relation. -/
theorem Derivable.isPreferential : IsPreferential S (Derivable S K) where
  refl := .refl
  left_equiv := .left_equiv
  right_weakening := .right_weakening
  cut := .cut
  cautious := .cautious
  or := .or

/-- The derivable assertions form the least preferential relation that contains `K`. -/
theorem Derivable.least (hR : IsPreferential S R) (hK : ∀ α β, K α β → R α β)
    (h : Derivable S K α β) : R α β := by
  induction h with
  | base h => exact hK _ _ h
  | refl => exact hR.refl _
  | left_equiv h₁ h₂ _ ih => exact hR.left_equiv h₁ h₂ ih
  | right_weakening h₁ _ ih => exact hR.right_weakening h₁ ih
  | cut _ _ ih₁ ih₂ => exact hR.cut ih₁ ih₂
  | cautious _ _ ih₁ ih₂ => exact hR.cautious ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact hR.or ih₁ ih₂

/-- Soundness and completeness of system **P**: an assertion can be derived from `K` if and only if
it holds in every preferential model in which the assertions of `K` hold. -/
theorem derivable_iff (hS : S.Compact) : Derivable S K α β ↔
    ∀ M : PreferentialModel.{max u v} S, (∀ γ δ, K γ δ → M.Cons γ δ) → M.Cons α β := by
  refine ⟨fun h M hM => h.least M.isPreferential hM, fun h => ?_⟩
  have hP : IsPreferential S (Derivable S K) := Derivable.isPreferential
  have := h (hP.model hS)
  rw [hP.model_cons hS] at this
  exact this fun _ _ => .base

end NonmonotonicLogic
