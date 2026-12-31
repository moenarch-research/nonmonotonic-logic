/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import NonmonotonicLogic

/-! All consequence relations over three worlds, and all default theories with one or two defaults
over two worlds. The rules and the computation of extensions are run on each of them, and the
numbers are compared with those of a separate program and, for two systems, with a known count. -/

namespace NonmonotonicLogicTest.Exhaustive

open NonmonotonicLogic Semantics

/-- The formulas are the numbers below `8`, read as sets of three worlds. -/
def bits : Semantics (Fin 3) (Fin 8) where
  sat w a := a.val.testBit w = true
  bot := 0
  imp a b := Fin.ofNat 8 ((7 ^^^ a.val) ||| b.val)
  not_sat_bot := by decide
  sat_imp := by decide +kernel

/-- Containment of the coded sets. It is entailment. -/
def sub (a b : Fin 8) : Bool := a.val &&& b.val == a.val

/-- Conjunction and disjunction of the coded sets. -/
def meet (a b : Fin 8) : Fin 8 := Fin.ofNat 8 (a.val &&& b.val)
/-- See `meet`. -/
def join (a b : Fin 8) : Fin 8 := Fin.ofNat 8 (a.val ||| b.val)

/-! A relation that is closed under system C is given by the least consequence `N a` of each
formula. These are the rules for a relation of this form. -/

/-- System C. -/
def cumulative (N : Fin 8 → Fin 8) : Bool :=
  (List.finRange 8).all fun a => sub (N a) a &&
    (List.finRange 8).all fun b => !sub (N a) b || N (meet a b) == N a

/-- The rule Or. -/
def orRule (N : Fin 8 → Fin 8) : Bool :=
  (List.finRange 8).all fun a =>
    (List.finRange 8).all fun b => sub (N (join a b)) (join (N a) (N b))

/-- Rational monotonicity. -/
def rational (N : Fin 8 → Fin 8) : Bool :=
  (List.finRange 8).all fun a => (List.finRange 8).all fun b =>
    meet (N a) b == 0 || sub (N (meet a b)) (N a)

theorem entails_iff : ∀ a b, bits.Entails a b ↔ sub a b = true := by
  unfold Semantics.Entails
  change ∀ a b, (∀ w : Fin 3, a.val.testBit w = true → b.val.testBit w = true) ↔ sub a b = true
  decide +kernel

theorem and_eq : ∀ a b, bits.and a b = meet a b := by decide +kernel
theorem or_eq : ∀ a b, bits.or a b = join a b := by decide +kernel
theorem sub_refl : ∀ a, sub a a = true := by decide +kernel
theorem sub_trans : ∀ a b c, sub a b = true → sub b c = true → sub a c = true := by decide +kernel
theorem sub_antisymm : ∀ a b, sub a b = true → sub b a = true → a = b := by decide +kernel
theorem sub_neg : ∀ a b, sub a (bits.neg b) = true ↔ meet a b = 0 := by decide +kernel
theorem sub_join : ∀ a b, sub a (join a b) = true ∧ sub b (join a b) = true := by decide +kernel
theorem join_sub : ∀ a b c, sub a c = true → sub b c = true → sub (join a b) c = true := by
  decide +kernel

/-- The relation given by `N`. -/
def rel (N : Fin 8 → Fin 8) (a b : Fin 8) : Prop := sub (N a) b = true

/-- The short form of system C agrees with the definition in the library. -/
theorem cumulative_iff (N : Fin 8 → Fin 8) : IsCumulative bits (rel N) ↔ cumulative N = true := by
  have key : cumulative N = true ↔
      ∀ a, sub (N a) a = true ∧ ∀ b, sub (N a) b = true → N (meet a b) = N a := by
    simp [cumulative, ← Bool.not_eq_true, imp_iff_not_or]
  rw [key]
  constructor
  · refine fun h a => ⟨h.refl a, fun b hb => sub_antisymm _ _ ?_ ?_⟩
    · exact and_eq a b ▸ h.cautious hb (sub_refl (N a))
    · exact h.cut (and_eq a b ▸ sub_refl (N (meet a b))) hb
  · intro h
    refine ⟨fun a => (h a).1, fun h₁ h₂ => ?_, fun h₁ h₂ => ?_, fun {a b c} h₁ h₂ => ?_,
      fun {a b c} h₁ h₂ => ?_⟩
    · rw [entails_iff] at h₁ h₂
      rw [sub_antisymm _ _ h₁ h₂]
      exact id
    · exact sub_trans _ _ _ h₂ ((entails_iff _ _).mp h₁)
    · rwa [rel, and_eq, (h a).2 b h₂] at h₁
    · rwa [rel, and_eq, (h a).2 b h₁]

/-- Every relation with system C has the form `rel N`, and `N` is determined by it. So the functions
that are counted below stand for all cumulative relations, each of them once. -/
theorem existsUnique_rel {R : Fin 8 → Fin 8 → Prop} (h : IsCumulative bits R) :
    ∃! N, rel N = R := by
  have hcode : ∀ p : Fin 3 → Bool, ∃ c : Fin 8, ∀ w : Fin 3, c.val.testBit w = p w := by
    decide +kernel
  have hN : ∀ a, ∃ c : Fin 8, ∀ b, sub c b = true ↔ R a b := fun a => by
    classical
    obtain ⟨c, hc⟩ := hcode fun w => decide (w ∈ normal bits R a)
    refine ⟨c, fun b => ?_⟩
    rw [← entails_iff, h.iff_normal (compact_of_finite bits)]
    refine forall_congr' fun w => imp_congr_left ?_
    change c.val.testBit w = true ↔ _
    rw [hc, decide_eq_true_iff]
  choose N hN using hN
  refine ⟨N, funext₂ fun a b => propext (hN a b), fun M hM => funext fun a => ?_⟩
  have hM' : ∀ b, sub (M a) b = true ↔ R a b := fun b => by rw [← hM]; rfl
  exact sub_antisymm _ _ ((hM' _).mpr ((hN a _).mp (sub_refl _)))
    ((hN a _).mpr ((hM' _).mp (sub_refl _)))

/-- The same for system P. -/
theorem preferential_iff (N : Fin 8 → Fin 8) :
    IsPreferential bits (rel N) ↔ (cumulative N && orRule N) = true := by
  have key : orRule N = true ↔ ∀ a b, sub (N (join a b)) (join (N a) (N b)) = true := by
    simp [orRule]
  rw [Bool.and_eq_true, ← cumulative_iff, key]
  refine ⟨fun h => ⟨h.toIsCumulative, fun a b => or_eq a b ▸
    h.or (sub_join (N a) (N b)).1 (sub_join (N a) (N b)).2⟩,
    fun h => ⟨h.1, fun {a b c} h₁ h₂ => ?_⟩⟩
  rw [rel, or_eq]
  exact sub_trans _ _ _ (h.2 a b) (join_sub _ _ _ h₁ h₂)

/-- The same for system R. -/
theorem rational_iff (N : Fin 8 → Fin 8) :
    IsRational bits (rel N) ↔ (cumulative N && orRule N && rational N) = true := by
  have key : rational N = true ↔
      ∀ a b, meet (N a) b ≠ 0 → sub (N (meet a b)) (N a) = true := by
    simp [rational, or_iff_not_imp_left]
  rw [Bool.and_eq_true, ← preferential_iff, key]
  refine ⟨fun h => ⟨h.toIsPreferential, fun a b hb => and_eq a b ▸
    h.rational (sub_refl (N a)) fun hn => hb ((sub_neg _ _).mp hn)⟩,
    fun h => ⟨h.1, fun {a b c} h₁ h₂ => ?_⟩⟩
  rw [rel, and_eq]
  exact sub_trans _ _ _ (h.2 a b fun hn => h₂ ((sub_neg _ _).mpr hn)) h₁

/-- All functions `N` with `N a ⊆ a`, as lists of values. -/
def candidates : List (List (Fin 8)) :=
  (List.finRange 8).foldr (fun a acc =>
    ((List.finRange 8).filter (sub · a)).flatMap fun x => acc.map (x :: ·)) [[]]

/-- The number of candidates with a property. -/
def count (p : (Fin 8 → Fin 8) → Bool) : ℕ :=
  candidates.countP fun l => p fun a => l.getD a 0

#guard candidates.length = 4096

-- 246 relations satisfy system C. Two of them do not satisfy Loop.
#guard count (fun N => cumulative N) = 246

/-- What can be reached from `a` in fewer than `n` steps of the relation given by `N`. -/
def reach (N : Fin 8 → Fin 8) (a : Fin 8) (n : ℕ) : List (Fin 8) :=
  (fun l => (List.finRange 8).filter fun b => b == a || l.any fun c => sub (N c) b)^[n] []

/-- Loop, for a relation given by `N`. In a chain without repetitions there are at most eight
formulas. -/
def loop (N : Fin 8 → Fin 8) : Bool :=
  (List.finRange 8).all fun a => (reach N a 8).all fun b => !sub (N b) a || sub (N a) b

/-- One more step does not reach anything new. -/
def closed (N : Fin 8 → Fin 8) : Bool := (List.finRange 8).all fun a => reach N a 9 == reach N a 8

-- Eight formulas in a chain are enough.
#guard count (fun N => closed N) = 4096

theorem mem_reach_succ {N : Fin 8 → Fin 8} {a b : Fin 8} {n : ℕ} :
    b ∈ reach N a (n + 1) ↔ b = a ∨ ∃ c ∈ reach N a n, rel N c b := by
  rw [reach, Function.iterate_succ_apply', ← reach]
  simp [rel]

/-- The same for system CL. -/
theorem cumulativeLoop_iff (N : Fin 8 → Fin 8) (hN : closed N = true) :
    IsCumulativeLoop bits (rel N) ↔ (cumulative N && loop N) = true := by
  have hN : ∀ a, reach N a 9 = reach N a 8 := by simpa [closed] using hN
  have key : ∀ a b, b ∈ reach N a 8 ↔ Relation.ReflTransGen (rel N) a b := by
    refine fun a b => ⟨?_, fun h => ?_⟩
    · have : ∀ n, ∀ b ∈ reach N a n, Relation.ReflTransGen (rel N) a b := by
        intro n
        induction n with
        | zero => simp [reach]
        | succ n ih =>
          intro b hb
          rcases mem_reach_succ.mp hb with rfl | ⟨c, hc, hcb⟩
          exacts [.refl, (ih c hc).tail hcb]
      exact this 8 b
    · induction h with
      | refl => exact mem_reach_succ.mpr (.inl rfl)
      | tail _ hbc ih => rw [← hN]; exact mem_reach_succ.mpr (.inr ⟨_, ih, hbc⟩)
  have hloop : loop N = true ↔
      ∀ a, ∀ b ∈ reach N a 8, rel N b a → rel N a b := by
    simp [loop, rel, or_iff_not_imp_left]
  rw [Bool.and_eq_true, ← cumulative_iff, hloop]
  exact ⟨fun h => ⟨h.toIsCumulative, fun a b hb => h.loop ((key a b).mp hb)⟩,
    fun h => ⟨h.1, fun {a b} hab => h.2 a b ((key a b).mpr hab)⟩⟩

#guard count (fun N => cumulative N && loop N) = 244

-- 35 relations satisfy system P. Over `k` worlds without absurd ones they correspond to the convex
-- geometries on `k` points, of which there are 1, 1, 3, 22 (OEIS A119770), and
-- 1 + 3 * 1 + 3 * 3 + 22 = 35.
#guard count (fun N => cumulative N && orRule N) = 35

-- Each of them satisfies Loop.
#guard count (fun N => cumulative N && orRule N && !loop N) = 0

-- 26 relations satisfy system R. They correspond to the total preorders on the worlds that are not
-- absurd, of which there are 1, 1, 3, 13; and 1 + 3 * 1 + 3 * 3 + 13 = 26.
#guard count (fun N => cumulative N && orRule N && rational N) = 26

/-! ### Default theories -/

/-- The four formulas over two worlds. -/
def formulas : List (Finset Bool) := [∅, {false}, {true}, Finset.univ]

/-- All 64 defaults with one justification. -/
def allDefaults : List (Default (Finset Bool)) :=
  formulas.flatMap fun α => formulas.flatMap fun β => formulas.map fun γ => ⟨α, [β], γ⟩

/-- The number of extensions of a theory without facts. -/
def extensions (ds : List (Default (Finset Bool))) : ℕ :=
  (extensionModels (finsets Bool) [] ds).card

-- Among the theories with one default 59 have one extension and 5 have none.
#guard allDefaults.countP (fun d => extensions [d] = 1) = 59
#guard allDefaults.countP (fun d => extensions [d] = 0) = 5

/-- The numbers of extensions of all theories with two defaults, in either order. -/
def pairs : List ℕ := allDefaults.flatMap fun d => allDefaults.map fun e => extensions [d, e]

#guard pairs.count 0 = 633 && pairs.count 1 = 3461 && pairs.count 2 = 2

/-- The 16 normal defaults. -/
def normalDefaults : List (Default (Finset Bool)) :=
  formulas.flatMap fun α => formulas.map fun γ => .normal α γ

/-- The same for normal defaults. None of these theories is without extension. -/
def normalPairs : List ℕ :=
  normalDefaults.flatMap fun d => normalDefaults.map fun e => extensions [d, e]

#guard normalPairs.count 0 = 0 && normalPairs.count 1 = 254 && normalPairs.count 2 = 2

/-- One default, checked in the kernel. -/
example : ∀ α γ : Finset Bool,
    (extensionModels (finsets Bool) [] [.normal α γ]).card = 1 := by decide +kernel

end NonmonotonicLogicTest.Exhaustive
