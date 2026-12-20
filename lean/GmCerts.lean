/-
  Universal orbit certificates valid for all `t ≥ 4` and `m ≥ t + 1`:
    1. `hasChordedCycle_M`    : deletion of matching edge `0^{00} - 0^{01}`
    2. `hasChordedCycle_C`    : deletion of cross edge    `0^{00} - 1^{00}`
    3. `hasInducedPath_010`   : non-edge `0^{00} → 0^{10}`
    4. `hasInducedPath_011`   : non-edge `0^{00} → 0^{11}`
    5. `hasInducedPath_110`   : non-edge `0^{00} → 1^{10}`
-/

import GmLemmas

namespace IndSat.Gm

/-- Helper: reduce `adj (mkV i a b) (mkV j c d)` when `i < m` and `j < m` via linear arithmetic
    on `i, j` (no `mod` left in the goal). -/
theorem adj_mkV_nat_iff {m : Nat} (hm : m ≥ 3) {i j : Nat} (hi : i < m) (hj : j < m)
    (a b c d : Bool) :
    (Gm m hm).adj (mkV m hm i a b) (mkV m hm j c d) ↔
      (j = i ∧ c = a ∧ d = !b) ∨
      ((if i + 1 < m then i + 1 else 0) = j ∧ b = c) ∨
      ((if j + 1 < m then j + 1 else 0) = i ∧ d = a) := by
  rw [adj_mkV_lt_iff hm hi hj]
  have hmi : (i + 1) % m = if i + 1 < m then i + 1 else 0 := by
    by_cases h : i + 1 < m
    · rw [ite_eq_left h, Nat.mod_eq_of_lt h]
    · rw [ite_eq_right h, show i + 1 = m by omega, Nat.mod_self]
  have hmj : (j + 1) % m = if j + 1 < m then j + 1 else 0 := by
    by_cases h : j + 1 < m
    · rw [ite_eq_left h, Nat.mod_eq_of_lt h]
    · rw [ite_eq_right h, show j + 1 = m by omega, Nat.mod_self]
  rw [hmi, hmj]
  exact ⟨fun h => h.elim Or.inl (fun h => h.elim (fun ⟨h1, h2⟩ => Or.inr (Or.inl ⟨h1.symm, h2⟩))
                                                  (fun ⟨h1, h2⟩ => Or.inr (Or.inr ⟨h1.symm, h2⟩))),
         fun h => h.elim Or.inl (fun h => h.elim (fun ⟨h1, h2⟩ => Or.inr (Or.inl ⟨h1.symm, h2⟩))
                                                  (fun ⟨h1, h2⟩ => Or.inr (Or.inr ⟨h1.symm, h2⟩)))⟩

/-- Clean `ne_of_mkV_lt`: two `mkV` vertices with `i, j < m` are unequal iff their tuples differ. -/
theorem mkV_ne_of_lt {m : Nat} (hm : m ≥ 3) {i j : Nat} (hi : i < m) (hj : j < m)
    {a b c d : Bool} (h : i ≠ j ∨ a ≠ c ∨ b ≠ d) :
    mkV m hm i a b ≠ mkV m hm j c d := by
  intro heq
  have := (mkV_eq_iff hm i j a b c d).mp heq
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
  rcases h with h | h | h
  · exact h this.1
  · exact h this.2.1
  · exact h this.2.2

/-! ### Fast deterministic edge solver -/

private theorem ite_succ_lt {a m : Nat} (h : a + 1 < m) :
    (if a + 1 < m then a + 1 else 0) = a + 1 := ite_eq_left h

private theorem ite_succ_eq {a m : Nat} (h : a + 1 = m) :
    (if a + 1 < m then a + 1 else 0) = 0 := ite_eq_right (by omega)

local macro "close_gm_iff" : tactic =>
  `(tactic| (
    first
    | exact Iff.rfl
    | (constructor <;> intro h <;>
        (try rcases h with h | h | h) <;>
        (try rcases h with ⟨h1, h2⟩) <;>
        (try exact False.elim (by omega)) <;>
        first
        | trivial | rfl | omega
        | (left; omega)
        | (right; omega)
        | (right; left; omega)
        | (right; right; omega)
        | (left; exact ⟨by omega, by omega⟩)
        | (right; left; exact ⟨by omega, by omega⟩)
        | (right; right; exact ⟨by omega, by omega⟩))))

local macro "solve_gm_pair" : tactic =>
  `(tactic| (
    simp only [Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true,
      and_false, false_and, and_true, true_and, or_false, false_or, true_or, or_true]
    repeat first | rw [ite_succ_lt (by omega)] | rw [ite_succ_eq (by omega)]
    first
    | close_gm_iff
    | (split <;> first | close_gm_iff | (split <;> close_gm_iff))))

/-! ### 1. Universal deletion certificate for matching edge `0^{00} - 0^{01}` (`σ_M`) -/

theorem delSat_M {t m : Nat} (ht : t ≥ 4) (hm : m ≥ t + 1) :
    ((Gm m (by omega)).delEdge (mkV m (by omega) 0 false false) (mkV m (by omega) 0 false true)).HasInducedCycle (2 * t) := by
  have hm3 : m ≥ 3 := by omega
  let f : Fin (2 * t) → GmV m := fun p =>
    if p.val = 0 then mkV m hm3 0 false false
    else if p.val = 1 then mkV m hm3 (m - 1) false false
    else if p.val = 2 then mkV m hm3 0 false true
    else if p.val = 3 then mkV m hm3 1 true false
    else if p.val ≤ t then mkV m hm3 (p.val - 2) false false
    else if p.val = t + 1 then mkV m hm3 (t - 1) false true
    else if p.val = t + 2 then mkV m hm3 (t - 2) true false
    else if p.val ≤ 2 * t - 2 then mkV m hm3 (2 * t - p.val) true true
    else mkV m hm3 1 false true
  -- Classify each index into its 9 pieces (with exact `Nat` bounds `< m`)
  have hcls : ∀ p : Fin (2 * t),
      (p.val = 0 ∧ f p = mkV m hm3 0 false false) ∨
      (p.val = 1 ∧ f p = mkV m hm3 (m - 1) false false) ∨
      (p.val = 2 ∧ f p = mkV m hm3 0 false true) ∨
      (p.val = 3 ∧ f p = mkV m hm3 1 true false) ∨
      (4 ≤ p.val ∧ p.val ≤ t ∧ f p = mkV m hm3 (p.val - 2) false false) ∨
      (p.val = t + 1 ∧ f p = mkV m hm3 (t - 1) false true) ∨
      (p.val = t + 2 ∧ f p = mkV m hm3 (t - 2) true false) ∨
      (t + 3 ≤ p.val ∧ p.val ≤ 2 * t - 2 ∧ f p = mkV m hm3 (2 * t - p.val) true true) ∨
      (p.val = 2 * t - 1 ∧ f p = mkV m hm3 1 false true) := fun p => by
    have hp := p.isLt; dsimp only [f]
    by_cases h0 : p.val = 0
    · exact Or.inl ⟨h0, by simp [h0]⟩
    · by_cases h1 : p.val = 1
      · exact Or.inr (Or.inl ⟨h1, by simp [h1]⟩)
      · by_cases h2 : p.val = 2
        · exact Or.inr (Or.inr (Or.inl ⟨h2, by simp [h2]⟩))
        · by_cases h3 : p.val = 3
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, by rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]⟩)))
          · by_cases h4 : p.val ≤ t
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h4, by rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]⟩))))
            · by_cases h5 : p.val = t + 1
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, by rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left h5]⟩)))))
              · by_cases h6 : p.val = t + 2
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h6, by rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_left h6]⟩))))))
                · by_cases h7 : p.val ≤ 2 * t - 2
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h7, by rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_left h7]⟩)))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7]⟩)))))))
  refine SimpleGraph.hasInducedCycle_delEdge_of_chorded
    (SimpleGraph.isChordedCycle_of_lt (k := 2 * t) (s := 2) (f := f) (by omega) (by omega) (by omega)
      (by simp [f]) (by simp [f]) ?_ ?_)
  · intro i j hlt
    rcases hcls i with ⟨hi, hfi⟩ | ⟨hi, hfi⟩ | ⟨hi, hfi⟩ | ⟨hi, hfi⟩ | ⟨hi1, hi2, hfi⟩ | ⟨hi, hfi⟩ | ⟨hi, hfi⟩ | ⟨hi1, hi2, hfi⟩ | ⟨hi, hfi⟩ <;>
    rcases hcls j with ⟨hj, hfj⟩ | ⟨hj, hfj⟩ | ⟨hj, hfj⟩ | ⟨hj, hfj⟩ | ⟨hj1, hj2, hfj⟩ | ⟨hj, hfj⟩ | ⟨hj, hfj⟩ | ⟨hj1, hj2, hfj⟩ | ⟨hj, hfj⟩ <;>
    (try omega) <;>
    (rw [hfi, hfj]; apply mkV_ne_of_lt hm3 (by omega) (by omega); first | (left; omega) | (right; left; decide) | (right; right; decide))
  · intro i j hlt
    rcases hcls i with ⟨hi, hfi⟩ | ⟨hi, hfi⟩ | ⟨hi, hfi⟩ | ⟨hi, hfi⟩ | ⟨hi1, hi2, hfi⟩ | ⟨hi, hfi⟩ | ⟨hi, hfi⟩ | ⟨hi1, hi2, hfi⟩ | ⟨hi, hfi⟩ <;>
    rcases hcls j with ⟨hj, hfj⟩ | ⟨hj, hfj⟩ | ⟨hj, hfj⟩ | ⟨hj, hfj⟩ | ⟨hj1, hj2, hfj⟩ | ⟨hj, hfj⟩ | ⟨hj, hfj⟩ | ⟨hj1, hj2, hfj⟩ | ⟨hj, hfj⟩ <;>
    (try omega) <;>
    (rw [hfi, hfj, adj_mkV_nat_iff hm3 (by omega) (by omega)]; solve_gm_pair)

/-! ### 2. Universal deletion certificate for cross edge `0^{00} - 1^{00}` (`σ_C`) -/

theorem delSat_C {t m : Nat} (ht : t ≥ 4) (hm : m ≥ t + 1) :
    ((Gm m (by omega)).delEdge (mkV m (by omega) 0 false false) (mkV m (by omega) 1 false false)).HasInducedCycle (2 * t) := by
  have hm3 : m ≥ 3 := by omega
  let f : Fin (2 * t) → GmV m := fun p =>
    if p.val = 0 then mkV m hm3 0 false false
    else if p.val ≤ t - 3 then mkV m hm3 (m - p.val) false false
    else if p.val = t - 2 then mkV m hm3 (m - t + 3) false true
    else if p.val ≤ 2 * t - 6 then mkV m hm3 (m + 5 + p.val - 2 * t) true true
    else if p.val = 2 * t - 5 then mkV m hm3 0 true true
    else if p.val = 2 * t - 4 then mkV m hm3 1 true false
    else if p.val = 2 * t - 3 then mkV m hm3 2 false false
    else if p.val = 2 * t - 2 then mkV m hm3 1 false false
    else mkV m hm3 1 false true
  have hcls : ∀ p : Fin (2 * t),
      (p.val = 0 ∧ f p = mkV m hm3 0 false false) ∨
      (1 ≤ p.val ∧ p.val ≤ t - 3 ∧ f p = mkV m hm3 (m - p.val) false false) ∨
      (p.val = t - 2 ∧ f p = mkV m hm3 (m - t + 3) false true) ∨
      (t - 1 ≤ p.val ∧ p.val ≤ 2 * t - 6 ∧ f p = mkV m hm3 (m + 5 + p.val - 2 * t) true true) ∨
      (p.val = 2 * t - 5 ∧ f p = mkV m hm3 0 true true) ∨
      (p.val = 2 * t - 4 ∧ f p = mkV m hm3 1 true false) ∨
      (p.val = 2 * t - 3 ∧ f p = mkV m hm3 2 false false) ∨
      (p.val = 2 * t - 2 ∧ f p = mkV m hm3 1 false false) ∨
      (p.val = 2 * t - 1 ∧ f p = mkV m hm3 1 false true) := fun p => by
    have hp := p.isLt; dsimp only [f]
    by_cases h0 : p.val = 0
    · exact Or.inl ⟨h0, by simp [h0]⟩
    · by_cases h1 : p.val ≤ t - 3
      · exact Or.inr (Or.inl ⟨by omega, h1, by rw [ite_eq_right h0, ite_eq_left h1]⟩)
      · by_cases h2 : p.val = t - 2
        · exact Or.inr (Or.inr (Or.inl ⟨h2, by rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]⟩))
        · by_cases h3 : p.val ≤ 2 * t - 6
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h3, by rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]⟩)))
          · by_cases h4 : p.val = 2 * t - 5
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, by rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]⟩))))
            · by_cases h5 : p.val = 2 * t - 4
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, by rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left h5]⟩)))))
              · by_cases h6 : p.val = 2 * t - 3
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h6, by rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_left h6]⟩))))))
                · by_cases h7 : p.val = 2 * t - 2
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h7, by rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_left h7]⟩)))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7]⟩)))))))
  refine SimpleGraph.hasInducedCycle_delEdge_of_chorded
    (SimpleGraph.isChordedCycle_of_lt (k := 2 * t) (s := 2 * t - 2) (f := f) (by omega) (by omega) (by omega)
      (by simp [f]) (by dsimp only [f]; simp [show ¬(2 * t - 2 = 0) by omega,
        show ¬(2 * t - 2 ≤ t - 3) by omega, show ¬(2 * t - 2 = t - 2) by omega,
        show ¬(2 * t - 2 ≤ 2 * t - 6) by omega, show ¬(2 * t - 2 = 2 * t - 5) by omega,
        show ¬(2 * t - 2 = 2 * t - 4) by omega, show ¬(2 * t - 2 = 2 * t - 3) by omega]) ?_ ?_)
  · intro i j hlt
    rcases hcls i with ⟨hi, hfi⟩ | ⟨hi1, hi2, hfi⟩ | ⟨hi, hfi⟩ | ⟨hi1, hi2, hfi⟩ | ⟨hi, hfi⟩ | ⟨hi, hfi⟩ | ⟨hi, hfi⟩ | ⟨hi, hfi⟩ | ⟨hi, hfi⟩ <;>
    rcases hcls j with ⟨hj, hfj⟩ | ⟨hj1, hj2, hfj⟩ | ⟨hj, hfj⟩ | ⟨hj1, hj2, hfj⟩ | ⟨hj, hfj⟩ | ⟨hj, hfj⟩ | ⟨hj, hfj⟩ | ⟨hj, hfj⟩ | ⟨hj, hfj⟩ <;>
    (try omega) <;>
    (rw [hfi, hfj]; apply mkV_ne_of_lt hm3 (by omega) (by omega); first | (left; omega) | (right; left; decide) | (right; right; decide))
  · intro i j hlt
    rcases hcls i with ⟨hi, hfi⟩ | ⟨hi1, hi2, hfi⟩ | ⟨hi, hfi⟩ | ⟨hi1, hi2, hfi⟩ | ⟨hi, hfi⟩ | ⟨hi, hfi⟩ | ⟨hi, hfi⟩ | ⟨hi, hfi⟩ | ⟨hi, hfi⟩ <;>
    rcases hcls j with ⟨hj, hfj⟩ | ⟨hj1, hj2, hfj⟩ | ⟨hj, hfj⟩ | ⟨hj1, hj2, hfj⟩ | ⟨hj, hfj⟩ | ⟨hj, hfj⟩ | ⟨hj, hfj⟩ | ⟨hj, hfj⟩ | ⟨hj, hfj⟩ <;>
    (try omega) <;>
    (rw [hfi, hfj, adj_mkV_nat_iff hm3 (by omega) (by omega)]; solve_gm_pair)

/-! ### 3–4. Universal non-edge certificates `0^{00} → 0^{10}` and `0^{00} → 0^{11}` -/

private theorem addSat_01x {t m : Nat} (ht : t ≥ 4) (hm : m ≥ t + 1) (lastB : Bool) :
    ((Gm m (by omega)).addEdge (mkV m (by omega) 0 false false) (mkV m (by omega) 0 true lastB)).HasInducedCycle (2 * t) := by
  have hm3 : m ≥ 3 := by omega
  let f : Fin (2 * t) → GmV m := fun p =>
    if p.val = 0 then mkV m hm3 0 false false
    else if p.val ≤ t - 1 then mkV m hm3 (m - p.val) false false
    else if p.val = t then mkV m hm3 (m - t + 1) false true
    else if p.val ≤ 2 * t - 2 then mkV m hm3 (m + 1 + p.val - 2 * t) true true
    else mkV m hm3 0 true lastB
  have hcls : ∀ p : Fin (2 * t),
      (p.val = 0 ∧ f p = mkV m hm3 0 false false) ∨
      (1 ≤ p.val ∧ p.val ≤ t - 1 ∧ f p = mkV m hm3 (m - p.val) false false) ∨
      (p.val = t ∧ f p = mkV m hm3 (m - t + 1) false true) ∨
      (t + 1 ≤ p.val ∧ p.val ≤ 2 * t - 2 ∧ f p = mkV m hm3 (m + 1 + p.val - 2 * t) true true) ∨
      (p.val = 2 * t - 1 ∧ f p = mkV m hm3 0 true lastB) := fun p => by
    have hp := p.isLt; dsimp only [f]
    by_cases h0 : p.val = 0
    · exact Or.inl ⟨h0, by simp [h0]⟩
    · by_cases h1 : p.val ≤ t - 1
      · exact Or.inr (Or.inl ⟨by omega, h1, by rw [ite_eq_right h0, ite_eq_left h1]⟩)
      · by_cases h2 : p.val = t
        · exact Or.inr (Or.inr (Or.inl ⟨h2, by rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]⟩))
        · by_cases h3 : p.val ≤ 2 * t - 2
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h3, by rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]⟩)))
  refine SimpleGraph.hasInducedCycle_addEdge_of_path
    (SimpleGraph.isInducedPath_of_lt (k := 2 * t) (f := f) (by omega)
      (by simp [f])
      (by dsimp only [f]; simp [show ¬(2 * t - 1 = 0) by omega,
        show ¬(2 * t - 1 ≤ t - 1) by omega, show ¬(2 * t - 1 = t) by omega,
        show ¬(2 * t - 1 ≤ 2 * t - 2) by omega]) ?_ ?_)
  · intro i j hlt
    rcases hcls i with ⟨hi, hfi⟩ | ⟨hi1, hi2, hfi⟩ | ⟨hi, hfi⟩ | ⟨hi1, hi2, hfi⟩ | ⟨hi, hfi⟩ <;>
    rcases hcls j with ⟨hj, hfj⟩ | ⟨hj1, hj2, hfj⟩ | ⟨hj, hfj⟩ | ⟨hj1, hj2, hfj⟩ | ⟨hj, hfj⟩ <;>
    (try omega) <;>
    (rw [hfi, hfj]; apply mkV_ne_of_lt hm3 (by omega) (by omega); cases lastB <;> first | (left; omega) | (right; left; decide) | (right; right; decide))
  · intro i j hlt
    rcases hcls i with ⟨hi, hfi⟩ | ⟨hi1, hi2, hfi⟩ | ⟨hi, hfi⟩ | ⟨hi1, hi2, hfi⟩ | ⟨hi, hfi⟩ <;>
    rcases hcls j with ⟨hj, hfj⟩ | ⟨hj1, hj2, hfj⟩ | ⟨hj, hfj⟩ | ⟨hj1, hj2, hfj⟩ | ⟨hj, hfj⟩ <;>
    (try omega) <;>
    (rw [hfi, hfj, adj_mkV_nat_iff hm3 (by omega) (by omega)]; cases lastB <;> solve_gm_pair)

theorem addSat_010 {t m : Nat} (ht : t ≥ 4) (hm : m ≥ t + 1) :
    ((Gm m (by omega)).addEdge (mkV m (by omega) 0 false false) (mkV m (by omega) 0 true false)).HasInducedCycle (2 * t) :=
  addSat_01x ht hm false

theorem addSat_011 {t m : Nat} (ht : t ≥ 4) (hm : m ≥ t + 1) :
    ((Gm m (by omega)).addEdge (mkV m (by omega) 0 false false) (mkV m (by omega) 0 true true)).HasInducedCycle (2 * t) :=
  addSat_01x ht hm true

/-! ### 5. Universal non-edge certificate `0^{00} → 1^{10}` (`σ_{1^{10}}`) -/

theorem addSat_110 {t m : Nat} (ht : t ≥ 4) (hm : m ≥ t + 1) :
    ((Gm m (by omega)).addEdge (mkV m (by omega) 0 false false) (mkV m (by omega) 1 true false)).HasInducedCycle (2 * t) := by
  have hm3 : m ≥ 3 := by omega
  let f : Fin (2 * t) → GmV m := fun p =>
    if p.val = 0 then mkV m hm3 0 false false
    else if p.val = 1 then mkV m hm3 1 false true
    else if p.val = 2 then mkV m hm3 2 true false
    else if p.val ≤ t - 1 then mkV m hm3 p.val false false
    else if p.val = t then mkV m hm3 t false true
    else if p.val = t + 1 then mkV m hm3 (t - 1) true false
    else if p.val ≤ 2 * t - 3 then mkV m hm3 (2 * t - p.val) true true
    else if p.val = 2 * t - 2 then mkV m hm3 2 false true
    else mkV m hm3 1 true false
  have hcls : ∀ p : Fin (2 * t),
      (p.val = 0 ∧ f p = mkV m hm3 0 false false) ∨
      (p.val = 1 ∧ f p = mkV m hm3 1 false true) ∨
      (p.val = 2 ∧ f p = mkV m hm3 2 true false) ∨
      (3 ≤ p.val ∧ p.val ≤ t - 1 ∧ f p = mkV m hm3 p.val false false) ∨
      (p.val = t ∧ f p = mkV m hm3 t false true) ∨
      (p.val = t + 1 ∧ f p = mkV m hm3 (t - 1) true false) ∨
      (t + 2 ≤ p.val ∧ p.val ≤ 2 * t - 3 ∧ f p = mkV m hm3 (2 * t - p.val) true true) ∨
      (p.val = 2 * t - 2 ∧ f p = mkV m hm3 2 false true) ∨
      (p.val = 2 * t - 1 ∧ f p = mkV m hm3 1 true false) := fun p => by
    have hp := p.isLt; dsimp only [f]
    by_cases h0 : p.val = 0
    · exact Or.inl ⟨h0, by simp [h0]⟩
    · by_cases h1 : p.val = 1
      · exact Or.inr (Or.inl ⟨h1, by rw [ite_eq_right h0, ite_eq_left h1]⟩)
      · by_cases h2 : p.val = 2
        · exact Or.inr (Or.inr (Or.inl ⟨h2, by rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]⟩))
        · by_cases h3 : p.val ≤ t - 1
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h3, by rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]⟩)))
          · by_cases h4 : p.val = t
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, by rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]⟩))))
            · by_cases h5 : p.val = t + 1
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, by rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left h5]⟩)))))
              · by_cases h6 : p.val ≤ 2 * t - 3
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h6, by rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_left h6]⟩))))))
                · by_cases h7 : p.val = 2 * t - 2
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h7, by rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_left h7]⟩)))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7]⟩)))))))
  refine SimpleGraph.hasInducedCycle_addEdge_of_path
    (SimpleGraph.isInducedPath_of_lt (k := 2 * t) (f := f) (by omega)
      (by simp [f])
      (by dsimp only [f]; simp [show ¬(2 * t - 1 = 0) by omega,
        show ¬(2 * t - 1 = 1) by omega, show ¬(2 * t - 1 = 2) by omega,
        show ¬(2 * t - 1 ≤ t - 1) by omega, show ¬(2 * t - 1 = t) by omega,
        show ¬(2 * t - 1 = t + 1) by omega, show ¬(2 * t - 1 ≤ 2 * t - 3) by omega,
        show ¬(2 * t - 1 = 2 * t - 2) by omega]) ?_ ?_)
  · intro i j hlt
    rcases hcls i with ⟨hi, hfi⟩ | ⟨hi, hfi⟩ | ⟨hi, hfi⟩ | ⟨hi1, hi2, hfi⟩ | ⟨hi, hfi⟩ | ⟨hi, hfi⟩ | ⟨hi1, hi2, hfi⟩ | ⟨hi, hfi⟩ | ⟨hi, hfi⟩ <;>
    rcases hcls j with ⟨hj, hfj⟩ | ⟨hj, hfj⟩ | ⟨hj, hfj⟩ | ⟨hj1, hj2, hfj⟩ | ⟨hj, hfj⟩ | ⟨hj, hfj⟩ | ⟨hj1, hj2, hfj⟩ | ⟨hj, hfj⟩ | ⟨hj, hfj⟩ <;>
    (try omega) <;>
    (rw [hfi, hfj]; apply mkV_ne_of_lt hm3 (by omega) (by omega); first | (left; omega) | (right; left; decide) | (right; right; decide))
  · intro i j hlt
    rcases hcls i with ⟨hi, hfi⟩ | ⟨hi, hfi⟩ | ⟨hi, hfi⟩ | ⟨hi1, hi2, hfi⟩ | ⟨hi, hfi⟩ | ⟨hi, hfi⟩ | ⟨hi1, hi2, hfi⟩ | ⟨hi, hfi⟩ | ⟨hi, hfi⟩ <;>
    rcases hcls j with ⟨hj, hfj⟩ | ⟨hj, hfj⟩ | ⟨hj, hfj⟩ | ⟨hj1, hj2, hfj⟩ | ⟨hj, hfj⟩ | ⟨hj, hfj⟩ | ⟨hj1, hj2, hfj⟩ | ⟨hj, hfj⟩ | ⟨hj, hfj⟩ <;>
    (try omega) <;>
    (rw [hfi, hfj, adj_mkV_nat_iff hm3 (by omega) (by omega)]; solve_gm_pair)

end IndSat.Gm
