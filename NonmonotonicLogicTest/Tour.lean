/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import NonmonotonicLogic
import Mathlib.Tactic.DeriveFintype

/-!
# Tweety can fly, until you learn more

Tweety is a bird. Can Tweety fly? Yes, one would say. Now you learn that Tweety is a penguin. You
have learned something new, nothing that you knew before was false, and still you take back a
conclusion.

In mathematics this never happens. What follows from some premises also follows if there are more of
them. This property is called **monotonicity**. Everyday reasoning does not have it, because its
rules have exceptions: birds *normally* fly, shops are *normally* open on Mondays. **Nonmonotonic
logic** asks which laws hold for such reasoning.
-/

namespace NonmonotonicLogicTest.Tour

open NonmonotonicLogic Semantics

/-!
# The most normal cases decide

One answer uses an order of normality. Consider the cases that are possible, and arrange them from
normal to strange. Then “if `A`, then normally `B`” means: `B` is true in the most normal cases
among those in which `A` is true.

```figure
r (0,0) "robin" "flies" .accent
p (1.2,0) "penguin" "does not fly"
j (2.4,0) "jetpack" "flies"
r -> p "less normal"
p -> j "less normal"
caption: Three possible birds. The third is a penguin with a jetpack.
```
-/

inductive Bird | robin | penguin | jetpack
  deriving DecidableEq, Fintype

/-- The smaller the number, the more normal is the case. -/
def rank : Bird → ℕ | .robin => 0 | .penguin => 1 | .jetpack => 2

/-- The three cases with their order, as a **preferential model**. -/
def model : PreferentialModel (finsets Bird) :=
  finiteModel (fun a b => rank a < rank b) (fun _ => lt_irrefl _) lt_trans

instance (A B : Finset Bird) : Decidable (model.Cons A B) :=
  inferInstanceAs (Decidable (∀ b : Bird,
    (b ∈ A ∧ ∀ c ∈ A, ¬ rank c < rank b) → b ∈ B))

/-!
A statement about Tweety is given here by the set of cases in which it is true. `model.Cons A B`
says “if `A`, then normally `B`”.
-/

abbrev bird : Finset Bird := {.robin, .penguin, .jetpack}

abbrev penguin : Finset Bird := {.penguin, .jetpack}

abbrev flies : Finset Bird := {.robin, .jetpack}

/-- Birds normally fly. Penguins are birds, and normally do not fly. -/
example : model.Cons bird flies ∧ penguin ⊆ bird ∧ model.Cons penguin fliesᶜ := by
  decide

/-- “Penguins normally fly” is false, but a penguin with a jetpack does. -/
example : ¬ model.Cons penguin flies ∧ model.Cons {.jetpack} flies := by decide

/-!
So each new piece of information can turn the conclusion around. For “penguin” the most normal case
of all, the robin, is no longer possible, and the next one takes its place.

# Which laws are left?

If more information can destroy conclusions, is there any logic in this at all? There is. These laws
hold in every preferential model. Read `A ⇝ B` as “if `A`, then normally `B`”:

| Law | From | infer |
| --- | --- | --- |
| Cautious monotonicity | `A ⇝ B` and `A ⇝ C` | `A and B ⇝ C` |
| Cut | `A and B ⇝ C` and `A ⇝ B` | `A ⇝ C` |
| Or | `A ⇝ C` and `B ⇝ C` | `A or B ⇝ C` |

The first law says that you may add what you would have expected anyway. With some simpler laws
these three form the system **P** of Kraus, Lehmann and Magidor. In Lean it is `IsPreferential`.

Other familiar laws are gone. From “penguins are birds” and “birds normally fly” does not follow
“penguins normally fly”. So one cannot chain two steps. This is not a separate problem. If the basic
laws hold (`IsCumulative`, all of the laws above except Or), then chaining is allowed exactly if
monotonicity holds. In the following statement `S.Entails A B` means that `B` is true whenever `A`
is, without exception.
-/

example {U F : Type} {S : Semantics U F} {R : F → F → Prop} (h : IsCumulative S R) :
    (∀ A B C, R A B → R B C → R A C) ↔
      ∀ A B C, S.Entails A B → R B C → R A C :=
  h.tfae_monotone.out 3 1

/-- In our model the chain breaks. -/
example : model.Cons penguin bird ∧ model.Cons bird flies ∧
    ¬ model.Cons penguin flies := by decide

/-!
# The laws and the pictures say the same

Perhaps there are other ways to reason with exceptions, which obey the laws of P but have nothing to
do with an order of normality? There are none. Every relation that satisfies P comes from a
preferential model.

The theorem is about any language with “not”, “and”, “or”, and with worlds in which its sentences
are true or false. It assumes that the logic is **compact**: what follows from infinitely many
premises already follows from finitely many of them. That is so for propositional logic
(`Formula.compact_classical`), and whenever there are only finitely many worlds.
-/

example {U F : Type} {S : Semantics U F} (hS : S.Compact) {R : F → F → Prop} :
    IsPreferential S R ↔ ∃ M : PreferentialModel.{0} S, M.Cons = R :=
  isPreferential_iff hS

/-!
In our example the cases stand in a row. In general a model may also contain cases that cannot be
compared, or several of the same rank. If all cases have a rank, one more law holds, **rational
monotonicity**: new information does no harm unless you expected its opposite. The library proves
the corresponding theorem for these models (`isRational_iff`). It also shows by an example that the
additional law does not follow from P (`exists_isPreferential_not_rational`).

# Rules that disagree

There is a second approach, the **default logic** of Reiter. It has no order of normality. It has
rules of the form “if `A` is believed, and nothing believed speaks against `B`, then believe `C`”.
Such a rule is written `A : B / C`. A set of beliefs that results from applying the rules as far as
possible is called an **extension**.

For birds we need two rules, and in both of them `B` and `C` are the same:
-/

def rules : List (Default (Finset Bird)) :=
  [.normal bird flies, .normal penguin fliesᶜ]

/-!
The library computes all extensions if there are finitely many cases. An extension is shown as the
set of cases that the beliefs leave open. The computation is proved to be correct
(`isExtension_iff_mem`).
-/

/-- Tweety is a bird, and we believe that it flies. -/
example : extensionModels (finsets Bird) [bird] rules = {{.robin, .jetpack}} := by
  decide +kernel

/-- Tweety is a penguin. Now there are two extensions. -/
example :
    extensionModels (finsets Bird) [penguin] rules = {{.penguin}, {.jetpack}} := by
  decide +kernel

/-!
The second result may surprise. Both rules can be applied to a penguin. Whichever is used first
blocks the other one. One extension believes in the penguin that does not fly, the other in the
jetpack. Default logic does not know that the rule for penguins is more specific and should win. We
have to say so, by naming the exception in the first rule:
-/

def betterRules : List (Default (Finset Bird)) :=
  [⟨bird, [flies ∩ penguinᶜ], flies⟩, .normal penguin fliesᶜ]

example : extensionModels (finsets Bird) [penguin] betterRules = {{.penguin}} := by
  decide +kernel

/-!
# A rule that defeats itself

Can it happen that there is no extension at all? Take the rule “if nothing speaks against Tweety’s
flying, believe that Tweety does not fly”. If you apply it, something speaks against flying, and you
should not have applied it. If you do not apply it, nothing speaks against flying, and you should.
-/

example : extensionModels (finsets Bird) [bird] [⟨bird, [flies], fliesᶜ⟩] = ∅ := by
  decide +kernel

/-!
In rules like “birds normally fly”, what must not be contradicted is just what one concludes. Reiter
called them **normal**. If all rules are normal, nothing of this kind can happen. For a compact
logic there is always an extension, even with infinitely many rules.
-/

example {U F : Type} {S : Semantics U F} {T : DefaultTheory F} (hT : T.IsNormal)
    (hS : S.Compact) : ∃ E, T.IsExtension S E :=
  hT.exists_isExtension hS

/-- And two different extensions always contradict each other, as with the penguin. -/
example {U F : Type} {S : Semantics U F} {T : DefaultTheory F} (hT : T.IsNormal)
    {E E' : Set F} (hE : T.IsExtension S E) (hE' : T.IsExtension S E')
    (hne : E ≠ E') : S.bot ∈ S.Cn (E ∪ E') :=
  by_contra fun h => hne (hT.eq_of_consistent hE hE' h)

end NonmonotonicLogicTest.Tour
