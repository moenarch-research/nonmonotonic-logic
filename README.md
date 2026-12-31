# nonmonotonic-logic

[![CI](https://github.com/moenarch-research/nonmonotonic-logic/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/nonmonotonic-logic/actions/workflows/ci.yml)

Preferential consequence relations after Kraus, Lehmann and Magidor, and Reiter’s default logic, in Lean 4 on top of Mathlib.

**[Tour with examples](https://moenarch-research.github.io/nonmonotonic-logic/)** · [all definitions and theorems](https://moenarch-research.github.io/nonmonotonic-logic/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`NonmonotonicLogic.Semantics`](NonmonotonicLogic/Semantics.lean) | the underlying classical logic: worlds, formulas, consequence and compactness; propositional logic, which is compact |
| [`NonmonotonicLogic.Rules`](NonmonotonicLogic/Rules.lean) | the systems C, CL, P and R of rules for `α \|~ β`, with their derived rules |
| [`NonmonotonicLogic.Models`](NonmonotonicLogic/Models.lean) | cumulative, preferential and ranked models with smoothness; each kind satisfies the rules of its system |
| [`NonmonotonicLogic.Representation`](NonmonotonicLogic/Representation.lean) | the four representation theorems, and completeness of system P for derivations from a knowledge base |
| [`NonmonotonicLogic.Separation`](NonmonotonicLogic/Separation.lean) | small models which show that no two of the systems are the same |
| [`NonmonotonicLogic.Default`](NonmonotonicLogic/Default.lean) | default theories and their extensions; minimality; normal theories always have an extension |
| [`NonmonotonicLogic.DefaultFinite`](NonmonotonicLogic/DefaultFinite.lean) | computes all extensions when there are finitely many worlds, with a proof that the list is correct |

For example:

```lean
theorem isPreferential_iff (hS : S.Compact) :
    IsPreferential S R ↔ ∃ M : PreferentialModel.{max u v} S, M.Cons = R

theorem isRational_iff (hS : S.Compact) :
    IsRational S R ↔ ∃ M : PreferentialModel.{max u v} S, M.IsRanked ∧ M.Cons = R

theorem DefaultTheory.IsNormal.exists_isExtension (hT : T.IsNormal) (hS : S.Compact) :
    ∃ E, T.IsExtension S E
```

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "NonmonotonicLogic"
git = "https://github.com/moenarch-research/nonmonotonic-logic"
rev = "v0.1.0"
```

Then `import NonmonotonicLogic`, or a single module. Version 0.1.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

The language is arbitrary. All that is needed is a set of worlds and a relation of truth that treats `⊥` and `→` classically. The language and the set of worlds may be infinite. Classical propositional logic is provided. First-order logic, which Reiter uses, is not set up here.

The representation theorems and the existence of extensions assume that the logic is compact, as the original papers do. A test shows that the representation theorems for cumulative and preferential relations fail without it. With finitely many worlds the logic is always compact.

In the models for systems C and CL a state is a consistent formula. Kraus, Lehmann and Magidor use classes of formulas instead.

A default may have any finite number of justifications, also none. Defaults with free variables stand for the set of their instances.

Not covered: rational closure, system Z, cumulative monotonic systems, the proof theory of default logic, seminormal defaults as a class, circumscription, autoepistemic logic, and logic programming.

## Related work

* [linglib](https://github.com/linglib-community/linglib), a library for linguistics, defines cumulative, preferential and rational relations between sets of worlds, preferential models, and the least preferential relation that contains given conditionals. It proves that preferential models are sound, and that with finitely many worlds the rational relations that preserve consistency are those of total preorders. It also treats plausibility measures and probability thresholds, which this library does not. The representation theorem for preferential relations is on its list of open tasks. Here it is proved, as are those for the systems C, CL and R.
* [formal-papers-2024](https://github.com/google-deepmind/formal-papers-2024) has a paper on nonmonotonic conditionals in formal concept analysis (arXiv:2410.04184). It shows that they satisfy the rules of a cumulative relation.
* [formal-papers-2026](https://github.com/google-deepmind/formal-papers-2026) has a paper on the incompleteness of quantified conditional logic (arXiv:2602.04073). There the conditional is a connective of the language. Here it is a relation between formulas.

A search on GitHub for default logic in Lean found nothing.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

The formulas in the exhaustive tests are the sets of three worlds. A cumulative relation is then given by the strongest consequence of each formula, which leaves 4096 candidates. The tests count 246 that satisfy C, 244 with Loop, 35 that satisfy P and 26 that satisfy R. A separate Python program, which is not part of this repository, found the same numbers. The number for P is the one expected from the known number of convex geometries, that for R the one expected from the number of total preorders. The extensions of all default theories with two defaults over two worlds are counted in the same way.

## References

* S. Kraus, D. Lehmann and M. Magidor, *Nonmonotonic reasoning, preferential models and cumulative logics*, Artificial Intelligence 44 (1990)
* D. Lehmann and M. Magidor, *What does a conditional knowledge base entail?*, Artificial Intelligence 55 (1992)
* R. Reiter, *A logic for default reasoning*, Artificial Intelligence 13 (1980)

## Origin

Written for moenarch-research.

## Licence

[Apache 2.0](LICENSE)
