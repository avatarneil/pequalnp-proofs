import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_284

private lemma edgeCons (x : Fin 6 → Bool) (a b : ℕ) (ha : a < 6) (hb : b < 6) (es : List (ℕ × ℕ)) :
    (∃ u v : Fin 6, (u.val, v.val) ∈ (a, b) :: es ∧ x u = true ∧ x v = true) ↔
    (x ⟨a, ha⟩ = true ∧ x ⟨b, hb⟩ = true) ∨
      ∃ u v : Fin 6, (u.val, v.val) ∈ es ∧ x u = true ∧ x v = true := by
  constructor
  · rintro ⟨u, v, h, hu, hv⟩
    rcases List.mem_cons.mp h with h | h
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Or.inl ⟨(show u = ⟨a, ha⟩ from Fin.ext h1) ▸ hu, (show v = ⟨b, hb⟩ from Fin.ext h2) ▸ hv⟩
    · exact Or.inr ⟨u, v, h, hu, hv⟩
  · rintro (⟨h1, h2⟩ | ⟨u, v, h, hu, hv⟩)
    · exact ⟨⟨a, ha⟩, ⟨b, hb⟩, List.mem_cons_self, h1, h2⟩
    · exact ⟨u, v, List.mem_cons_of_mem _ h, hu, hv⟩

end PEqualNP.Outside.L_meta_284

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_meta_284 :
    ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
    C = ({ gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 11]⟩], output := 12 } : PEqualNP.CircuitLowerBounds.Circuit) →
    PEqualNP.MetaComplexity.Monotone2 C ∧ C.size = 7 ∧
    ∀ x : Fin 6 → Bool, ((List.ofFn x).count true ≤ 2 → (C.eval (List.ofFn x) = true ↔
        (∃ u v : Fin 6, (u.val, v.val) ∈ ([(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5)] : List (ℕ × ℕ)) ∧ x u = true ∧ x v = true))) ∧
      (¬ (C.eval (List.ofFn x) = true ↔
        (∃ u v : Fin 6, (u.val, v.val) ∈ ([(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5)] : List (ℕ × ℕ)) ∧ x u = true ∧ x v = true)) ↔ (x 3 = true ∧ x 4 = true ∧ x 5 = true ∧ ¬ (∃ u v : Fin 6, (u.val, v.val) ∈ ([(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5)] : List (ℕ × ℕ)) ∧ x u = true ∧ x v = true))) := by
  rintro C rfl
  refine ⟨?_, rfl, ?_⟩
  · intro gate hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩
  · intro x
    simp only [
      PEqualNP.Outside.L_meta_284.edgeCons x 0 1 (by decide) (by decide),
      PEqualNP.Outside.L_meta_284.edgeCons x 0 2 (by decide) (by decide),
      PEqualNP.Outside.L_meta_284.edgeCons x 1 2 (by decide) (by decide),
      PEqualNP.Outside.L_meta_284.edgeCons x 0 3 (by decide) (by decide),
      PEqualNP.Outside.L_meta_284.edgeCons x 1 4 (by decide) (by decide),
      PEqualNP.Outside.L_meta_284.edgeCons x 2 5 (by decide) (by decide),
      List.not_mem_nil, false_and, exists_false, or_false]
    have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
      funext i
      fin_cases i <;> rfl
    rw [hx]
    generalize x 0 = a; generalize x 1 = b; generalize x 2 = c
    generalize x 3 = d; generalize x 4 = e; generalize x 5 = f
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide
