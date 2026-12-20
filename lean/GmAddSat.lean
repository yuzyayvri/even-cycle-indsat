/-
  Non-edge orbit certificates `σ_d`: induced `P_{2t}` from `0^{00}` to `d^{00}`
  for all `t ≥ 4`, `t + 1 ≤ m ≤ 4*t - 1`, `¬(m ≤ 2*t ∧ m % 3 = (2*t) % 3)`,
  and `2 ≤ d ≤ m / 2`, built compositionally from `PathKit.IndPath`.
-/

import PathKit

namespace IndSat.Gm

/-! ### Reusable small-path adjacency helper -/

private theorem ne_of_block_gap {m : Nat} (hm : m ≥ 3) {i j : Nat} (hi : i < m) (hj : j < m)
    (h1 : j ≠ i) (h2 : if i + 1 < m then i + 1 ≠ j else 0 ≠ j)
    (h3 : if j + 1 < m then j + 1 ≠ i else 0 ≠ i) (a b c d : Bool) :
    ¬ (Gm m hm).adj (mkV m hm i a b) (mkV m hm j c d) := by
  rw [adj_mkV_nat_iff hm hi hj]
  rintro (⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
  · exact h1 h
  · split at h2 <;> split at h <;> first | exact h2 h | omega
  · split at h3 <;> split at h <;> first | exact h3 h | omega

private theorem adj_mkV_small_iff {m : Nat} (hm : m ≥ 3) {i j : Nat}
    (hi : i + 1 < m) (hj : j + 1 < m) (a b c d : Bool) :
    (Gm m hm).adj (mkV m hm i a b) (mkV m hm j c d) ↔
      (j = i ∧ c = a ∧ d = !b) ∨ (i + 1 = j ∧ b = c) ∨ (j + 1 = i ∧ d = a) := by
  rw [adj_mkV_nat_iff hm (by omega) (by omega), ite_eq_left hi, ite_eq_left hj]

private theorem adj_step_fwd {m : Nat} (hm : m ≥ 3) {i : Nat} (hi : i + 1 < m) (a b d : Bool) :
    (Gm m hm).adj (mkV m hm i a b) (mkV m hm (i + 1) b d) :=
  (adj_mkV_nat_iff hm (by omega) (by omega) a b b d).mpr (Or.inr (Or.inl ⟨by rw [ite_eq_left hi], rfl⟩))

private theorem adj_step_wrap {m : Nat} (hm : m ≥ 3) (a b d : Bool) :
    (Gm m hm).adj (mkV m hm (m - 1) a b) (mkV m hm 0 b d) :=
  (adj_mkV_nat_iff hm (by omega) (by omega) a b b d).mpr
    (Or.inr (Or.inl ⟨by rw [ite_eq_right (by omega)], rfl⟩))

private theorem adj_intra {m : Nat} (hm : m ≥ 3) {i : Nat} (hi : i < m) (a b : Bool) :
    (Gm m hm).adj (mkV m hm i a b) (mkV m hm i a (!b)) :=
  (adj_mkV_nat_iff hm hi hi a b a (!b)).mpr (Or.inl ⟨rfl, rfl, rfl⟩)

/-! ### Helper to build an `IndPath` from a short explicit list (with fast check) -/

private theorem not_adj_mkV_if_false {m : Nat} (hm : m ≥ 3) {i j : Nat} (hi : i < m) (hj : j < m)
    {a b c d : Bool}
    (h1 : j = i → a = c → b = d → True) -- unused dummy
    (h0 : j ≠ i ∨ c ≠ a ∨ d ≠ !b)
    (h2 : (if i + 1 < m then i + 1 else 0) ≠ j ∨ b ≠ c)
    (h3 : (if j + 1 < m then j + 1 else 0) ≠ i ∨ d ≠ a) :
    ¬ (Gm m hm).adj (mkV m hm i a b) (mkV m hm j c d) := by
  rw [adj_mkV_nat_iff hm hi hj]
  rintro (⟨e1, e2, e3⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩)
  · rcases h0 with h | h | h <;> exact h (by assumption)
  · rcases h2 with h | h <;> exact h (by assumption)
  · rcases h3 with h | h <;> exact h (by assumption)

/-- Fast helper for `snoc` when appending a vertex `mkV i a b` to an `IndPath` `P`. -/
private theorem adj_mkV_nat_symm {m : Nat} (hm : m ≥ 3) {i j : Nat} (hi : i < m) (hj : j < m)
    (a b c d : Bool) :
    (Gm m hm).adj (mkV m hm i a b) (mkV m hm j c d) →
      (j = i ∧ c = a ∧ d = !b) ∨
      ((if i + 1 < m then i + 1 else 0) = j ∧ b = c) ∨
      ((if j + 1 < m then j + 1 else 0) = i ∧ d = a) :=
  (adj_mkV_nat_iff hm hi hj a b c d).mp

private theorem mkV_eq_of_nat {m : Nat} (hm : m ≥ 3) {i j : Nat} (hi : i < m) (hj : j < m)
    {a b c d : Bool} (h1 : i = j) (h2 : a = c) (h3 : b = d) :
    mkV m hm i a b = mkV m hm j c d := by
  subst h1; subst h2; subst h3; rfl

/-! ### 1. Right-turn suffix `suffR(m, d, s)` (`d + 3 ≤ s ≤ m`) -/

/-- Specification of `suffR(m, d, s)`: length `2*(s-d) - 1`, from `(d+2)^{00}` (if `s < m` or `m ≥ d+4`)
    or `(d+2)^{01}` (if `s = m = d+3`), ending at `d^{00}`. -/
private def suffR_lt {m : Nat} (hm : m ≥ 3) (d s : Nat) (hd : 1 ≤ d) (hs1 : d + 3 ≤ s) (hs2 : s < m) :
    { P : IndPath m hm //
      P.verts.length = 2 * (s - d) - 1 ∧
      P.head = mkV m hm (d + 2) false false ∧
      P.last = mkV m hm d false false ∧
      ∀ v ∈ P.verts, ∃ q a b, d ≤ q ∧ q ≤ s ∧ v = mkV m hm q a b ∧
        (q = d → a = false ∧ b = false) ∧
        (q = d + 1 → a = false ∧ b = true) ∧
        (q = s → a = false ∧ b = true) ∧
        (q = d + 2 → (a = false ∧ b = false) ∨ (a = true ∧ b = true) ∨ (s = d + 3 ∧ a = true ∧ b = false)) } :=
  if hbase : s = d + 3 then
    -- 5 vertices: (d+2)^{00}, (d+3)^{01}, (d+2)^{10}, (d+1)^{01}, d^{00}
    let P0 := IndPath.single (m := m) (hm := hm) (mkV m hm (d + 2) false false)
    let P1 := P0.snoc (mkV m hm (d + 3) false true)
      (adj_step_fwd hm (by omega) false false true)
      (by simp [P0, IndPath.single]; exact (mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega))).symm)
      (by intro x hx _; simpa [P0, IndPath.single, IndPath.last] using hx)
    let P2 := P1.snoc (mkV m hm (d + 2) true false)
      (by have h := adj_step_fwd hm (i := d + 2) (by omega) true false true
          rw [show d + 2 + 1 = d + 3 by omega] at h; exact (Gm m hm).symm h)
      (by simp [P1, P0, IndPath.snoc, IndPath.append, IndPath.single]
          exact ⟨mkV_ne_of_lt hm (by omega) (by omega) (Or.inr (Or.inl (Bool.false_ne_true ·.symm))),
                 mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega))⟩)
      (by intro x hx hadj
          simp [P1, P0, IndPath.snoc, IndPath.append, IndPath.single, IndPath.last] at hx ⊢
          rcases hx with rfl | rfl
          · exfalso
            rcases adj_mkV_nat_symm hm (by omega) (by omega) _ _ _ _ hadj with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · exact Bool.false_ne_true h.symm
            · rw [ite_eq_left (by omega)] at h; omega
            · rw [ite_eq_left (by omega)] at h; omega
          · rfl)
    let P3 := P2.snoc (mkV m hm (d + 1) false true)
      ((Gm m hm).symm (adj_step_fwd hm (by omega) false true false))
      (by simp [P2, P1, P0, IndPath.snoc, IndPath.append, IndPath.single]
          exact ⟨mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)),
                 mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)),
                 mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega))⟩)
      (by intro x hx hadj
          simp [P2, P1, P0, IndPath.snoc, IndPath.append, IndPath.single, IndPath.last] at hx ⊢
          rcases hx with rfl | rfl | rfl
          · exfalso
            rcases adj_mkV_nat_symm hm (by omega) (by omega) _ _ _ _ hadj with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
            · omega
            · rw [ite_eq_left (by omega)] at h; omega
            · exact Bool.false_ne_true h.symm
          · exfalso
            exact ne_of_block_gap hm (by omega) (by omega) (by omega)
              (by by_cases hw : d + 3 + 1 < m
                  · rw [ite_eq_left hw]; omega
                  · rw [ite_eq_right hw]; omega)
              (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
          · rfl)
    let P4 := P3.snoc (mkV m hm d false false)
      ((Gm m hm).symm (adj_step_fwd hm (by omega) false false true))
      (by simp [P3, P2, P1, P0, IndPath.snoc, IndPath.append, IndPath.single]
          exact ⟨mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)),
                 mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)),
                 mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)),
                 mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega))⟩)
      (by intro x hx hadj
          simp [P3, P2, P1, P0, IndPath.snoc, IndPath.append, IndPath.single, IndPath.last] at hx ⊢
          rcases hx with rfl | rfl | rfl | rfl
          · exfalso
            exact ne_of_block_gap hm (by omega) (by omega) (by omega)
              (by by_cases hw : d + 2 + 1 < m
                  · rw [ite_eq_left hw]; omega
                  · rw [ite_eq_right hw]; omega)
              (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
          · exfalso
            exact ne_of_block_gap hm (by omega) (by omega) (by omega)
              (by by_cases hw : d + 3 + 1 < m
                  · rw [ite_eq_left hw]; omega
                  · rw [ite_eq_right hw]; omega)
              (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
          · exfalso
            exact ne_of_block_gap hm (by omega) (by omega) (by omega)
              (by by_cases hw : d + 2 + 1 < m
                  · rw [ite_eq_left hw]; omega
                  · rw [ite_eq_right hw]; omega)
              (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
          · rfl)
    ⟨P4,
     by simp [P4, P3, P2, P1, P0, IndPath.snoc, IndPath.append, IndPath.single]; omega,
     by simp [P4, P3, P2, P1, P0, IndPath.snoc, IndPath.append, IndPath.single, IndPath.head],
     by simp [P4, P3, P2, P1, P0, IndPath.snoc, IndPath.append, IndPath.single, IndPath.last],
     by intro v hv
        simp [P4, P3, P2, P1, P0, IndPath.snoc, IndPath.append, IndPath.single] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨d + 2, false, false, by omega, by omega, rfl, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨d + 3, false, true, by omega, by omega, rfl, fun h => by omega, fun h => by omega, fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩
        · exact ⟨d + 2, true, false, by omega, by omega, rfl, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => Or.inr (Or.inr ⟨hbase, rfl, rfl⟩)⟩
        · exact ⟨d + 1, false, true, by omega, by omega, rfl, fun h => by omega, fun _ => ⟨rfl, rfl⟩, fun h => by omega, fun h => by omega⟩
        · exact ⟨d, false, false, by omega, by omega, rfl, fun _ => ⟨rfl, rfl⟩, fun h => by omega, fun h => by omega, fun h => by omega⟩⟩
  else
    -- `s ≥ d + 4`: runPos `[d+2, s-1]` + `[s^{01}, (s-1)^{10}]` + runNeg `[s-2, d+2]` + `[(d+1)^{01}, d^{00}]`
    let top := runPos hm (d + 2) (s - d - 2) false (by omega) ⟨by omega, by omega⟩
    let tip := (IndPath.single (m := m) (hm := hm) (mkV m hm s false true)).snoc (mkV m hm (s - 1) true false)
      ((Gm m hm).symm (by have h := adj_step_fwd hm (i := s - 1) (by omega) true false true
                          rwa [show s - 1 + 1 = s by omega] at h))
      (by simp [IndPath.single]; exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)))
      (by intro x hx _; simpa [IndPath.single, IndPath.last] using hx)
    let bot := runNeg hm (d + 2) (s - 2) true (by omega) ⟨by omega, by omega⟩
    let tail := (IndPath.single (m := m) (hm := hm) (mkV m hm (d + 1) false true)).snoc (mkV m hm d false false)
      ((Gm m hm).symm (adj_step_fwd hm (by omega) false false true))
      (by simp [IndPath.single]; exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)))
      (by intro x hx _; simpa [IndPath.single, IndPath.last] using hx)
    let A := top.append tip
      (by rw [runPos_last]; simp [tip, IndPath.snoc, IndPath.append, IndPath.single, IndPath.head]
          have : d + 1 + (s - d - 2) = s - 1 := by omega
          rw [this]; have h := adj_step_fwd hm (i := s - 1) (by omega) false false true
          rwa [show s - 1 + 1 = s by omega] at h)
      (by intro x hx y hy heq
          rcases (mem_runPos_iff hm _ _ _ _ _ x).mp hx with ⟨q, hq1, hq2, rfl⟩
          simp [tip, IndPath.snoc, IndPath.append, IndPath.single] at hy
          rcases hy with rfl | rfl
          · exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)) heq
          · exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inr (Or.inl (by decide))) heq)
      (by intro x hx y hy hadj
          rcases (mem_runPos_iff hm _ _ _ _ _ x).mp hx with ⟨q, hq1, hq2, rfl⟩
          simp [tip, IndPath.snoc, IndPath.append, IndPath.single] at hy
          have hlast : top.last = mkV m hm (s - 1) false false := by
            rw [runPos_last]; congr 1; omega
          have hhead : tip.head = mkV m hm s false true := rfl
          rcases hy with rfl | rfl
          · rcases adj_mkV_nat_symm hm (by omega) (by omega) _ _ _ _ hadj with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · omega
            · rw [ite_eq_left (by omega)] at h; exact ⟨by rw [hlast]; congr 1; omega, rfl⟩
            · split at h <;> omega
          · exfalso
            rcases adj_mkV_nat_symm hm (by omega) (by omega) _ _ _ _ hadj with ⟨_, h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
            · exact Bool.false_ne_true h.symm
            · exact Bool.false_ne_true h
            · by_cases hw : s - 1 + 1 < m
              · rw [ite_eq_left hw] at h; omega
              · rw [ite_eq_right hw] at h; omega)
    let B := A.append bot
      (by rw [IndPath.append_last, runNeg_head]
          simp [tip, IndPath.snoc, IndPath.append, IndPath.single, IndPath.last]
          have h := adj_step_fwd hm (i := s - 2) (by omega) true true false
          rw [show s - 2 + 1 = s - 1 by omega] at h
          exact (Gm m hm).symm h)
      (by intro x hx y hy heq
          rcases (mem_runNeg_iff hm _ _ _ _ _ y).mp hy with ⟨r, hr1, hr2, rfl⟩
          rcases (IndPath.mem_append_iff _ _ _ _ _ x).mp hx with hx1 | hx2
          · rcases (mem_runPos_iff hm _ _ _ _ _ x).mp hx1 with ⟨q, hq1, hq2, rfl⟩
            exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inr (Or.inl (by decide))) heq
          · simp [tip, IndPath.snoc, IndPath.append, IndPath.single] at hx2
            rcases hx2 with rfl | rfl
            · exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)) heq
            · exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)) heq)
      (by intro x hx y hy hadj
          rcases (mem_runNeg_iff hm _ _ _ _ _ y).mp hy with ⟨r, hr1, hr2, rfl⟩
          have hAlast : A.last = mkV m hm (s - 1) true false := by
            rw [IndPath.append_last]; rfl
          have hBhead : bot.head = mkV m hm (s - 2) true true := runNeg_head hm _ _ _ _ _
          rcases (IndPath.mem_append_iff _ _ _ _ _ x).mp hx with hx1 | hx2
          · exfalso
            rcases (mem_runPos_iff hm _ _ _ _ _ x).mp hx1 with ⟨q, hq1, hq2, rfl⟩
            rcases adj_mkV_nat_symm hm (by omega) (by omega) _ _ _ _ hadj with ⟨_, h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
            · exact Bool.false_ne_true h.symm
            · exact Bool.false_ne_true h
            · exact Bool.false_ne_true h.symm
          · simp [tip, IndPath.snoc, IndPath.append, IndPath.single] at hx2
            rcases hx2 with rfl | rfl
            · exfalso
              rcases adj_mkV_nat_symm hm (by omega) (by omega) _ _ _ _ hadj with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
              · omega
              · split at h <;> omega
              · rw [ite_eq_left (by omega)] at h; omega
            · rcases adj_mkV_nat_symm hm (by omega) (by omega) _ _ _ _ hadj with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
              · omega
              · split at h <;> omega
              · rw [ite_eq_left (by omega)] at h; exact ⟨hAlast.symm, by rw [hBhead]; congr 1; omega⟩)
    let C := B.append tail
      (by rw [IndPath.append_last, runNeg_last]
          simp [tail, IndPath.snoc, IndPath.append, IndPath.single, IndPath.head]
          exact (Gm m hm).symm (adj_step_fwd hm (by omega) false true true))
      (by intro x hx y hy heq
          simp [tail, IndPath.snoc, IndPath.append, IndPath.single] at hy
          rcases (IndPath.mem_append_iff _ _ _ _ _ x).mp hx with hxA | hxB
          · rcases (IndPath.mem_append_iff _ _ _ _ _ x).mp hxA with hx1 | hx2
            · rcases (mem_runPos_iff hm _ _ _ _ _ x).mp hx1 with ⟨q, hq1, hq2, rfl⟩
              rcases hy with rfl | rfl <;> exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)) heq
            · simp [tip, IndPath.snoc, IndPath.append, IndPath.single] at hx2
              rcases hx2 with rfl | rfl <;> rcases hy with rfl | rfl <;>
                exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)) heq
          · rcases (mem_runNeg_iff hm _ _ _ _ _ x).mp hxB with ⟨r, hr1, hr2, rfl⟩
            rcases hy with rfl | rfl <;> exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)) heq)
      (by intro x hx y hy hadj
          have hBlast : B.last = mkV m hm (d + 2) true true := by
            rw [IndPath.append_last, runNeg_last]
          have hThead : tail.head = mkV m hm (d + 1) false true := rfl
          simp [tail, IndPath.snoc, IndPath.append, IndPath.single] at hy
          rcases (IndPath.mem_append_iff _ _ _ _ _ x).mp hx with hxA | hxB
          · exfalso
            rcases (IndPath.mem_append_iff _ _ _ _ _ x).mp hxA with hx1 | hx2
            · rcases (mem_runPos_iff hm _ _ _ _ _ x).mp hx1 with ⟨q, hq1, hq2, rfl⟩
              rcases hy with rfl | rfl
              · rcases adj_mkV_nat_symm hm (by omega) (by omega) _ _ _ _ hadj with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
                · omega
                · split at h <;> omega
                · exact absurd h (by decide)
              · exact ne_of_block_gap hm (by omega) (by omega) (by omega)
                  (by by_cases hw : q + 1 < m
                      · rw [ite_eq_left hw]; omega
                      · rw [ite_eq_right hw]; omega)
                  (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
            · simp [tip, IndPath.snoc, IndPath.append, IndPath.single] at hx2
              rcases hx2 with rfl | rfl <;> rcases hy with rfl | rfl <;>
                exact ne_of_block_gap hm (by omega) (by omega) (by omega)
                  (by first | (rw [ite_eq_left (by omega)]; omega)
                            | (by_cases hw : s + 1 < m
                               · rw [ite_eq_left hw]; omega
                               · rw [ite_eq_right hw]; omega))
                  (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
          · rcases (mem_runNeg_iff hm _ _ _ _ _ x).mp hxB with ⟨r, hr1, hr2, rfl⟩
            rcases hy with rfl | rfl
            · rcases adj_mkV_nat_symm hm (by omega) (by omega) _ _ _ _ hadj with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
              · omega
              · split at h <;> omega
              · rw [ite_eq_left (by omega)] at h; exact ⟨by rw [hBlast]; congr 1; omega, rfl⟩
            · exfalso
              exact ne_of_block_gap hm (by omega) (by omega) (by omega)
                (by by_cases hw : r + 1 < m
                    · rw [ite_eq_left hw]; omega
                    · rw [ite_eq_right hw]; omega)
                (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj)
    ⟨C,
     by simp only [C, B, A, IndPath.append_length, top, bot, runPos_length, runNeg_length]
        simp [tip, tail, IndPath.snoc, IndPath.append, IndPath.single]; omega,
     by simp only [C, B, A, IndPath.append_head]; exact runPos_head hm _ _ _ _ _,
     by simp only [C, IndPath.append_last]; rfl,
     by intro v hv
        rcases (IndPath.mem_append_iff _ _ _ _ _ v).mp hv with hB | hT
        · rcases (IndPath.mem_append_iff _ _ _ _ _ v).mp hB with hA | hBot
          · rcases (IndPath.mem_append_iff _ _ _ _ _ v).mp hA with hTop | hTip
            · rcases (mem_runPos_iff hm _ _ _ _ _ v).mp hTop with ⟨q, hq1, hq2, rfl⟩
              exact ⟨q, false, false, by omega, by omega, rfl,
                fun h => by omega, fun h => by omega, fun h => by omega, fun _ => Or.inl ⟨rfl, rfl⟩⟩
            · simp [tip, IndPath.snoc, IndPath.append, IndPath.single] at hTip
              rcases hTip with rfl | rfl
              · exact ⟨s, false, true, by omega, by omega, rfl,
                  fun h => by omega, fun h => by omega, fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩
              · exact ⟨s - 1, true, false, by omega, by omega, rfl,
                  fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
          · rcases (mem_runNeg_iff hm _ _ _ _ _ v).mp hBot with ⟨r, hr1, hr2, rfl⟩
            exact ⟨r, true, true, by omega, by omega, rfl,
              fun h => by omega, fun h => by omega, fun h => by omega, fun _ => Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        · simp [tail, IndPath.snoc, IndPath.append, IndPath.single] at hT
          rcases hT with rfl | rfl
          · exact ⟨d + 1, false, true, by omega, by omega, rfl,
              fun h => by omega, fun _ => ⟨rfl, rfl⟩, fun h => by omega, fun h => by omega⟩
          · exact ⟨d, false, false, by omega, by omega, rfl,
              fun _ => ⟨rfl, rfl⟩, fun h => by omega, fun h => by omega, fun h => by omega⟩⟩

/-- Right-turn suffix for `s = m` (`d + 3 ≤ m`, `d ≥ 1`):
    uses `0^{11}` at the turn. Length `2*(m - d) - 1`, ending at `d^{00}`. -/
private def suffR_eq_m {m : Nat} (hm : m ≥ 3) (d : Nat) (hd : 2 ≤ d) (hdm : d + 3 ≤ m) :
    { P : IndPath m hm //
      P.verts.length = 2 * (m - d) - 1 ∧
      P.head = (if m = d + 3 then mkV m hm (d + 2) false true else mkV m hm (d + 2) false false) ∧
      P.last = mkV m hm d false false ∧
      ∀ v ∈ P.verts,
        (v = mkV m hm 0 true true) ∨
        (∃ q a b, d ≤ q ∧ q < m ∧ v = mkV m hm q a b ∧
          (q = d → a = false ∧ b = false) ∧
          (q = d + 1 → a = false ∧ b = true) ∧
          (q = m - 1 → b = true) ∧
          (q = d + 2 → (m ≠ d + 3 ∧ a = false ∧ b = false) ∨ (a = true ∧ b = true) ∨ (m = d + 3 ∧ a = false ∧ b = true))) } :=
  if hbase : m = d + 3 then
    -- 5 vertices: (d+2)^{01}, 0^{11}, (d+2)^{11}, (d+1)^{01}, d^{00}
    let P0 := IndPath.single (m := m) (hm := hm) (mkV m hm (d + 2) false true)
    let P1 := P0.snoc (mkV m hm 0 true true)
      (by have h := adj_step_wrap hm false true true; rwa [show m - 1 = d + 2 by omega] at h)
      (by simp [P0, IndPath.single]; exact (mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega))).symm)
      (by intro x hx _; simpa [P0, IndPath.single, IndPath.last] using hx)
    let P2 := P1.snoc (mkV m hm (d + 2) true true)
      ((Gm m hm).symm (by have h := adj_step_wrap hm true true true; rwa [show m - 1 = d + 2 by omega] at h))
      (by simp [P1, P0, IndPath.snoc, IndPath.append, IndPath.single]
          exact ⟨mkV_ne_of_lt hm (by omega) (by omega) (Or.inr (Or.inl (Bool.false_ne_true ·.symm))),
                 mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega))⟩)
      (by intro x hx hadj
          simp [P1, P0, IndPath.snoc, IndPath.append, IndPath.single, IndPath.last] at hx ⊢
          rcases hx with rfl | rfl
          · exfalso
            rcases adj_mkV_nat_symm hm (by omega) (by omega) _ _ _ _ hadj with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · exact Bool.false_ne_true h.symm
            · rw [ite_eq_right (by omega)] at h; omega
            · rw [ite_eq_right (by omega)] at h; omega
          · rfl)
    let P3 := P2.snoc (mkV m hm (d + 1) false true)
      ((Gm m hm).symm (adj_step_fwd hm (by omega) false true true))
      (by simp [P2, P1, P0, IndPath.snoc, IndPath.append, IndPath.single]
          exact ⟨mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)),
                 mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)),
                 mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega))⟩)
      (by intro x hx hadj
          simp [P2, P1, P0, IndPath.snoc, IndPath.append, IndPath.single, IndPath.last] at hx ⊢
          rcases hx with rfl | rfl | rfl
          · exfalso
            rcases adj_mkV_nat_symm hm (by omega) (by omega) _ _ _ _ hadj with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
            · omega
            · rw [ite_eq_right (by omega)] at h; omega
            · exact Bool.false_ne_true h.symm
          · exfalso
            exact ne_of_block_gap hm (by omega) (by omega) (by omega)
              (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
          · rfl)
    let P4 := P3.snoc (mkV m hm d false false)
      ((Gm m hm).symm (adj_step_fwd hm (by omega) false false true))
      (by simp [P3, P2, P1, P0, IndPath.snoc, IndPath.append, IndPath.single]
          exact ⟨mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)),
                 mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)),
                 mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)),
                 mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega))⟩)
      (by intro x hx hadj
          simp [P3, P2, P1, P0, IndPath.snoc, IndPath.append, IndPath.single, IndPath.last] at hx ⊢
          rcases hx with rfl | rfl | rfl | rfl
          · exfalso
            exact ne_of_block_gap hm (by omega) (by omega) (by omega)
              (by rw [ite_eq_right (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
          · exfalso
            exact ne_of_block_gap hm (by omega) (by omega) (by omega)
              (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
          · exfalso
            exact ne_of_block_gap hm (by omega) (by omega) (by omega)
              (by rw [ite_eq_right (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
          · rfl)
    ⟨P4,
     by simp [P4, P3, P2, P1, P0, IndPath.snoc, IndPath.append, IndPath.single]; omega,
     by simp [P4, P3, P2, P1, P0, IndPath.snoc, IndPath.append, IndPath.single, IndPath.head, hbase],
     by simp [P4, P3, P2, P1, P0, IndPath.snoc, IndPath.append, IndPath.single, IndPath.last],
     by intro v hv
        simp [P4, P3, P2, P1, P0, IndPath.snoc, IndPath.append, IndPath.single] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact Or.inr ⟨d + 2, false, true, by omega, by omega, rfl, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => Or.inr (Or.inr ⟨hbase, rfl, rfl⟩)⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨d + 2, true, true, by omega, by omega, rfl, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        · exact Or.inr ⟨d + 1, false, true, by omega, by omega, rfl, fun h => by omega, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun h => by omega⟩
        · exact Or.inr ⟨d, false, false, by omega, by omega, rfl, fun _ => ⟨rfl, rfl⟩, fun h => by omega, fun h => by omega, fun h => by omega⟩⟩
  else
    -- `m ≥ d + 4`: runPos `[d+2; m-2]` + `[(m-1)^{01}, 0^{11}]` + runNeg `[m-1; d+2]` + `[(d+1)^{01}, d^{00}]`
    let top := runPos hm (d + 2) (m - d - 3) false (by omega) (by omega)
    let tip := (IndPath.single (m := m) (hm := hm) (mkV m hm (m - 1) false true)).snoc (mkV m hm 0 true true)
      (adj_step_wrap hm false true true)
      (by simp [IndPath.single]; exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)))
      (by intro x hx _; simpa [IndPath.single, IndPath.last] using hx)
    let bot := runNeg hm (d + 2) (m - 1) true (by omega) (by omega)
    let tail := (IndPath.single (m := m) (hm := hm) (mkV m hm (d + 1) false true)).snoc (mkV m hm d false false)
      ((Gm m hm).symm (adj_step_fwd hm (by omega) false false true))
      (by simp [IndPath.single]; exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)))
      (by intro x hx _; simpa [IndPath.single, IndPath.last] using hx)
    let A := top.append tip
      (by rw [runPos_last]; simp [tip, IndPath.snoc, IndPath.append, IndPath.single, IndPath.head]
          have : d + 1 + (m - d - 3) = m - 2 := by omega
          rw [this]; have h := adj_step_fwd hm (i := m - 2) (by omega) false false true
          rwa [show m - 2 + 1 = m - 1 by omega] at h)
      (by intro x hx y hy heq
          rcases (mem_runPos_iff hm _ _ _ _ _ x).mp hx with ⟨q, hq1, hq2, rfl⟩
          simp [tip, IndPath.snoc, IndPath.append, IndPath.single] at hy
          rcases hy with rfl | rfl <;> exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)) heq)
      (by intro x hx y hy hadj
          rcases (mem_runPos_iff hm _ _ _ _ _ x).mp hx with ⟨q, hq1, hq2, rfl⟩
          simp [tip, IndPath.snoc, IndPath.append, IndPath.single] at hy
          have hlast : top.last = mkV m hm (m - 2) false false := by rw [runPos_last]; congr 1; omega
          have hhead : tip.head = mkV m hm (m - 1) false true := rfl
          rcases hy with rfl | rfl
          · rcases adj_mkV_nat_symm hm (by omega) (by omega) _ _ _ _ hadj with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · omega
            · rw [ite_eq_left (by omega)] at h; exact ⟨by rw [hlast]; congr 1; omega, rfl⟩
            · rw [ite_eq_right (by omega)] at h; omega
          · exfalso
            exact ne_of_block_gap hm (by omega) (by omega) (by omega)
              (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj)
    let B := A.append bot
      (by rw [IndPath.append_last, runNeg_head]
          simp [tip, IndPath.snoc, IndPath.append, IndPath.single, IndPath.last]
          exact (Gm m hm).symm (adj_step_wrap hm true true true))
      (by intro x hx y hy heq
          rcases (mem_runNeg_iff hm _ _ _ _ _ y).mp hy with ⟨r, hr1, hr2, rfl⟩
          rcases (IndPath.mem_append_iff _ _ _ _ _ x).mp hx with hx1 | hx2
          · rcases (mem_runPos_iff hm _ _ _ _ _ x).mp hx1 with ⟨q, hq1, hq2, rfl⟩
            exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inr (Or.inl (by decide))) heq
          · simp [tip, IndPath.snoc, IndPath.append, IndPath.single] at hx2
            rcases hx2 with rfl | rfl
            · exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inr (Or.inl (by decide))) heq
            · exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)) heq)
      (by intro x hx y hy hadj
          rcases (mem_runNeg_iff hm _ _ _ _ _ y).mp hy with ⟨r, hr1, hr2, rfl⟩
          have hAlast : A.last = mkV m hm 0 true true := by rw [IndPath.append_last]; rfl
          have hBhead : bot.head = mkV m hm (m - 1) true true := runNeg_head hm _ _ _ _ _
          rcases (IndPath.mem_append_iff _ _ _ _ _ x).mp hx with hx1 | hx2
          · exfalso
            rcases (mem_runPos_iff hm _ _ _ _ _ x).mp hx1 with ⟨q, hq1, hq2, rfl⟩
            rcases adj_mkV_nat_symm hm (by omega) (by omega) _ _ _ _ hadj with ⟨_, h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
            · exact Bool.false_ne_true h.symm
            · exact Bool.false_ne_true h
            · exact Bool.false_ne_true h.symm
          · simp [tip, IndPath.snoc, IndPath.append, IndPath.single] at hx2
            rcases hx2 with rfl | rfl
            · exfalso
              rcases adj_mkV_nat_symm hm (by omega) (by omega) _ _ _ _ hadj with ⟨_, h, _⟩ | ⟨hl, _⟩ | ⟨_, h⟩
              · exact absurd h (by decide)
              · rw [ite_eq_right (by omega)] at hl; omega
              · exact absurd h (by decide)
            · rcases adj_mkV_nat_symm hm (by omega) (by omega) _ _ _ _ hadj with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
              · omega
              · rw [ite_eq_left (by omega)] at h; omega
              · by_cases hr_last : r = m - 1
                · exact ⟨hAlast.symm, by rw [hBhead, hr_last]⟩
                · rw [ite_eq_left (by omega)] at h; omega)
    let C := B.append tail
      (by rw [IndPath.append_last, runNeg_last]
          simp [tail, IndPath.snoc, IndPath.append, IndPath.single, IndPath.head]
          exact (Gm m hm).symm (adj_step_fwd hm (by omega) false true true))
      (by intro x hx y hy heq
          simp [tail, IndPath.snoc, IndPath.append, IndPath.single] at hy
          rcases (IndPath.mem_append_iff _ _ _ _ _ x).mp hx with hxA | hxB
          · rcases (IndPath.mem_append_iff _ _ _ _ _ x).mp hxA with hx1 | hx2
            · rcases (mem_runPos_iff hm _ _ _ _ _ x).mp hx1 with ⟨q, hq1, hq2, rfl⟩
              rcases hy with rfl | rfl <;> exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)) heq
            · simp [tip, IndPath.snoc, IndPath.append, IndPath.single] at hx2
              rcases hx2 with rfl | rfl <;> rcases hy with rfl | rfl <;>
                exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)) heq
          · rcases (mem_runNeg_iff hm _ _ _ _ _ x).mp hxB with ⟨r, hr1, hr2, rfl⟩
            rcases hy with rfl | rfl <;> exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)) heq)
      (by intro x hx y hy hadj
          have hBlast : B.last = mkV m hm (d + 2) true true := by rw [IndPath.append_last, runNeg_last]
          have hThead : tail.head = mkV m hm (d + 1) false true := rfl
          simp [tail, IndPath.snoc, IndPath.append, IndPath.single] at hy
          rcases (IndPath.mem_append_iff _ _ _ _ _ x).mp hx with hxA | hxB
          · exfalso
            rcases (IndPath.mem_append_iff _ _ _ _ _ x).mp hxA with hx1 | hx2
            · rcases (mem_runPos_iff hm _ _ _ _ _ x).mp hx1 with ⟨q, hq1, hq2, rfl⟩
              rcases hy with rfl | rfl
              · rcases adj_mkV_nat_symm hm (by omega) (by omega) _ _ _ _ hadj with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
                · omega
                · rw [ite_eq_left (by omega)] at h; omega
                · exact absurd h (by decide)
              · exact ne_of_block_gap hm (by omega) (by omega) (by omega)
                  (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
            · simp [tip, IndPath.snoc, IndPath.append, IndPath.single] at hx2
              rcases hx2 with rfl | rfl <;> rcases hy with rfl | rfl <;>
                exact ne_of_block_gap hm (by omega) (by omega) (by omega)
                  (by first | (rw [ite_eq_right (by omega)]; omega) | (rw [ite_eq_left (by omega)]; omega))
                  (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
          · rcases (mem_runNeg_iff hm _ _ _ _ _ x).mp hxB with ⟨r, hr1, hr2, rfl⟩
            rcases hy with rfl | rfl
            · rcases adj_mkV_nat_symm hm (by omega) (by omega) _ _ _ _ hadj with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
              · omega
              · by_cases hr_last : r = m - 1
                · rw [ite_eq_right (by omega)] at h; omega
                · rw [ite_eq_left (by omega)] at h; omega
              · rw [ite_eq_left (by omega)] at h; exact ⟨by rw [hBlast]; congr 1; omega, rfl⟩
            · exfalso
              exact ne_of_block_gap hm (by omega) (by omega) (by omega)
                (by by_cases hr_last : r = m - 1
                    · rw [ite_eq_right (by omega)]; omega
                    · rw [ite_eq_left (by omega)]; omega)
                (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj)
    ⟨C,
     by simp only [C, B, A, IndPath.append_length, top, bot, runPos_length, runNeg_length]
        simp [tip, tail, IndPath.snoc, IndPath.append, IndPath.single]; omega,
     by simp only [C, B, A, IndPath.append_head, ite_eq_right hbase]; exact runPos_head hm _ _ _ _ _,
     by simp only [C, IndPath.append_last]; rfl,
     by intro v hv
        rcases (IndPath.mem_append_iff _ _ _ _ _ v).mp hv with hB | hT
        · rcases (IndPath.mem_append_iff _ _ _ _ _ v).mp hB with hA | hBot
          · rcases (IndPath.mem_append_iff _ _ _ _ _ v).mp hA with hTop | hTip
            · rcases (mem_runPos_iff hm _ _ _ _ _ v).mp hTop with ⟨q, hq1, hq2, rfl⟩
              exact Or.inr ⟨q, false, false, by omega, by omega, rfl, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => Or.inl ⟨hbase, rfl, rfl⟩⟩
            · simp [tip, IndPath.snoc, IndPath.append, IndPath.single] at hTip
              rcases hTip with rfl | rfl
              · exact Or.inr ⟨m - 1, false, true, by omega, by omega, rfl, fun h => by omega, fun h => by omega, fun _ => rfl, fun h => by omega⟩
              · exact Or.inl rfl
          · rcases (mem_runNeg_iff hm _ _ _ _ _ v).mp hBot with ⟨r, hr1, hr2, rfl⟩
            exact Or.inr ⟨r, true, true, by omega, by omega, rfl, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        · simp [tail, IndPath.snoc, IndPath.append, IndPath.single] at hT
          rcases hT with rfl | rfl
          · exact Or.inr ⟨d + 1, false, true, by omega, by omega, rfl, fun h => by omega, fun _ => ⟨rfl, rfl⟩, fun h => by omega, fun h => by omega⟩
          · exact Or.inr ⟨d, false, false, by omega, by omega, rfl, fun _ => ⟨rfl, rfl⟩, fun h => by omega, fun h => by omega, fun h => by omega⟩⟩

/-! ### 2. Left U-turn prefix `leftTurn(m, s)` (`1 ≤ s`, `s + 2 ≤ m`) -/

private def leftTurn {m : Nat} (hm : m ≥ 3) (s : Nat) (hs1 : 1 ≤ s) (hs2 : s + 2 ≤ m) :
    { P : IndPath m hm //
      P.verts.length = 2 * s + 2 ∧
      P.head = mkV m hm 0 false false ∧
      P.last = mkV m hm 0 true true ∧
      ∀ v ∈ P.verts,
        v = mkV m hm 0 false false ∨ v = mkV m hm 0 true true ∨
        (∃ q a b, m - s ≤ q ∧ q < m ∧ v = mkV m hm q a b ∧
          (q = m - s → a = false)) } :=
  if hbase : s = 1 then
    -- 4 vertices: 0^{00}, (m-1)^{00}, (m-1)^{01}, 0^{11}
    let P0 := IndPath.single (m := m) (hm := hm) (mkV m hm 0 false false)
    let P1 := P0.snoc (mkV m hm (m - 1) false false)
      ((Gm m hm).symm (adj_step_wrap hm false false false))
      (by simp [P0, IndPath.single]; exact (mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega))).symm)
      (by intro x hx _; simpa [P0, IndPath.single, IndPath.last] using hx)
    let P2 := P1.snoc (mkV m hm (m - 1) false true)
      (adj_intra hm (by omega) false false)
      (by simp [P1, P0, IndPath.snoc, IndPath.append, IndPath.single]
          exact ⟨mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)),
                 mkV_ne_of_lt hm (by omega) (by omega) (Or.inr (Or.inr (by decide)))⟩)
      (by intro x hx hadj
          simp [P1, P0, IndPath.snoc, IndPath.append, IndPath.single, IndPath.last] at hx ⊢
          rcases hx with rfl | rfl
          · exfalso
            rcases adj_mkV_nat_symm hm (by omega) (by omega) _ _ _ _ hadj with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
            · omega
            · rw [ite_eq_left (by omega)] at h; omega
            · exact Bool.false_ne_true h.symm
          · rfl)
    let P3 := P2.snoc (mkV m hm 0 true true)
      (adj_step_wrap hm false true true)
      (by simp [P2, P1, P0, IndPath.snoc, IndPath.append, IndPath.single]
          exact ⟨mkV_ne_of_lt hm (by omega) (by omega) (Or.inr (Or.inl (Bool.false_ne_true ·.symm))),
                 mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)),
                 mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega))⟩)
      (by intro x hx hadj
          simp [P2, P1, P0, IndPath.snoc, IndPath.append, IndPath.single, IndPath.last] at hx ⊢
          rcases hx with rfl | rfl | rfl
          · exfalso
            rcases adj_mkV_nat_symm hm (by omega) (by omega) _ _ _ _ hadj with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · exact Bool.false_ne_true h.symm
            · rw [ite_eq_left (by omega)] at h; omega
            · rw [ite_eq_left (by omega)] at h; omega
          · exfalso
            rcases adj_mkV_nat_symm hm (by omega) (by omega) _ _ _ _ hadj with ⟨h, _, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
            · omega
            · exact Bool.false_ne_true h
            · rw [ite_eq_left (by omega)] at h; omega
          · rfl)
    ⟨P3,
     by simp [P3, P2, P1, P0, IndPath.snoc, IndPath.append, IndPath.single]; omega,
     by simp [P3, P2, P1, P0, IndPath.snoc, IndPath.append, IndPath.single, IndPath.head],
     by simp [P3, P2, P1, P0, IndPath.snoc, IndPath.append, IndPath.single, IndPath.last],
     by intro v hv
        simp [P3, P2, P1, P0, IndPath.snoc, IndPath.append, IndPath.single] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨m - 1, false, false, by omega, by omega, rfl, fun _ => rfl⟩)
        · exact Or.inr (Or.inr ⟨m - 1, false, true, by omega, by omega, rfl, fun _ => rfl⟩)
        · exact Or.inr (Or.inl rfl)⟩
  else
    -- `s ≥ 2`: `0^{00}` + runNeg `[m-s, m-1]` + `(m-s)^{01}` + runPos `[m-s+1, m-1]` + `0^{11}`
    let top := runNeg hm (m - s) (m - 1) false (by omega) (by omega)
    let bot := runPos hm (m - s + 1) (s - 1) true (by omega) (by omega)
    let P1 := top.cons (mkV m hm 0 false false)
      (by rw [runNeg_head]; exact (Gm m hm).symm (adj_step_wrap hm false false false))
      (by intro hm'; rcases (mem_runNeg_iff hm _ _ _ _ _ _).mp hm' with ⟨q, hq1, hq2, heq⟩
          exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)) heq)
      (by intro y hy hadj
          rcases (mem_runNeg_iff hm _ _ _ _ _ y).mp hy with ⟨q, hq1, hq2, rfl⟩
          rcases adj_mkV_nat_symm hm (by omega) (by omega) _ _ _ _ hadj with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · omega
          · rw [ite_eq_left (by omega)] at h; omega
          · by_cases hq_last : q = m - 1
            · rw [hq_last, runNeg_head]
            · rw [ite_eq_left (by omega)] at h; omega)
    let P2 := P1.snoc (mkV m hm (m - s) false true)
      (by have hl : P1.last = mkV m hm (m - s) false false :=
            (IndPath.append_last (IndPath.single _) top _ _ _).trans (runNeg_last hm _ _ _ _ _)
          rw [hl]; exact adj_intra hm (by omega) false false)
      (by intro hm'
          simp only [P1, IndPath.cons, IndPath.append, IndPath.single, List.mem_append, List.mem_singleton] at hm'
          rcases hm' with heq | hmem
          · exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)) heq
          · rcases (mem_runNeg_iff hm _ _ _ _ _ _).mp hmem with ⟨q, hq1, hq2, heq⟩
            by_cases hq_lo : q = m - s
            · subst hq_lo; exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inr (Or.inr (Bool.false_ne_true ·.symm))) heq
            · exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)) heq)
      (by intro x hx hadj
          have hlast : P1.last = mkV m hm (m - s) false false :=
            (IndPath.append_last (IndPath.single _) top _ _ _).trans (runNeg_last hm _ _ _ _ _)
          simp only [P1, IndPath.cons, IndPath.append, IndPath.single, List.mem_append, List.mem_singleton] at hx
          rcases hx with rfl | hmem
          · exfalso
            rcases adj_mkV_nat_symm hm (by omega) (by omega) _ _ _ _ hadj with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · omega
            · rw [ite_eq_left (by omega)] at h; omega
            · by_cases hw : m - s + 1 < m
              · rw [ite_eq_left hw] at h; omega
              · rw [ite_eq_right hw] at h; omega
          · rcases (mem_runNeg_iff hm _ _ _ _ _ x).mp hmem with ⟨q, hq1, hq2, rfl⟩
            rcases adj_mkV_nat_symm hm (by omega) (by omega) _ _ _ _ hadj with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
            · rw [hlast]; congr 1; omega
            · exfalso
              by_cases hw : q + 1 < m
              · rw [ite_eq_left hw] at h; omega
              · rw [ite_eq_right hw] at h; omega
            · exfalso; exact Bool.false_ne_true h.symm)
    let P3 := P2.append bot
      (by have hlast : P2.last = mkV m hm (m - s) false true := IndPath.append_last P1 (IndPath.single _) _ _ _
          rw [hlast, runPos_head]
          exact adj_step_fwd hm (by omega) false true true)
      (by intro x hx y hy heq
          rcases (mem_runPos_iff hm _ _ _ _ _ y).mp hy with ⟨r, hr1, hr2, rfl⟩
          simp only [P2, P1, IndPath.snoc, IndPath.cons, IndPath.append, IndPath.single, List.mem_append, List.mem_singleton] at hx
          rcases hx with (rfl | hmem) | rfl
          · exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)) heq
          · rcases (mem_runNeg_iff hm _ _ _ _ _ x).mp hmem with ⟨q, hq1, hq2, rfl⟩
            exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inr (Or.inl Bool.false_ne_true)) heq
          · exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)) heq)
      (by intro x hx y hy hadj
          have hlast : P2.last = mkV m hm (m - s) false true := IndPath.append_last P1 (IndPath.single _) _ _ _
          have hhead : bot.head = mkV m hm (m - s + 1) true true := runPos_head hm _ _ _ _ _
          rcases (mem_runPos_iff hm _ _ _ _ _ y).mp hy with ⟨r, hr1, hr2, rfl⟩
          simp only [P2, P1, IndPath.snoc, IndPath.cons, IndPath.append, IndPath.single, List.mem_append, List.mem_singleton] at hx
          rcases hx with (rfl | hmem) | rfl
          · exfalso
            rcases adj_mkV_nat_symm hm (by omega) (by omega) _ _ _ _ hadj with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
            · omega
            · rw [ite_eq_left (by omega)] at h; omega
            · exact Bool.false_ne_true h.symm
          · exfalso
            rcases (mem_runNeg_iff hm _ _ _ _ _ x).mp hmem with ⟨q, hq1, hq2, rfl⟩
            rcases adj_mkV_nat_symm hm (by omega) (by omega) _ _ _ _ hadj with ⟨_, h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
            · exact Bool.false_ne_true h.symm
            · exact Bool.false_ne_true h
            · exact Bool.false_ne_true h.symm
          · rcases adj_mkV_nat_symm hm (by omega) (by omega) _ _ _ _ hadj with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · omega
            · rw [ite_eq_left (by omega)] at h; exact ⟨hlast.symm, by rw [hhead]; congr 1; omega⟩
            · by_cases hw : r + 1 < m
              · rw [ite_eq_left hw] at h; omega
              · rw [ite_eq_right hw] at h; omega)
    let P4 := P3.snoc (mkV m hm 0 true true)
      (by rw [IndPath.append_last, runPos_last]
          have : m - s + 1 + (s - 1) - 1 = m - 1 := by omega
          rw [this]; exact adj_step_wrap hm true true true)
      (by intro hm'
          rcases (IndPath.mem_append_iff _ _ _ _ _ _).mp hm' with h1 | h2
          · simp only [P2, P1, IndPath.snoc, IndPath.cons, IndPath.append, IndPath.single, List.mem_append, List.mem_singleton] at h1
            rcases h1 with (heq | hmem) | heq
            · exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inr (Or.inl (Bool.false_ne_true ·.symm))) heq
            · rcases (mem_runNeg_iff hm _ _ _ _ _ _).mp hmem with ⟨q, hq1, hq2, heq⟩
              exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)) heq
            · exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)) heq.symm
          · rcases (mem_runPos_iff hm _ _ _ _ _ _).mp h2 with ⟨r, hr1, hr2, heq⟩
            exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)) heq)
      (by intro x hx hadj
          have hlast : P3.last = mkV m hm (m - 1) true true := by
            rw [IndPath.append_last, runPos_last]; congr 1; omega
          rcases (IndPath.mem_append_iff _ _ _ _ _ x).mp hx with h1 | h2
          · exfalso
            simp only [P2, P1, IndPath.snoc, IndPath.cons, IndPath.append, IndPath.single, List.mem_append, List.mem_singleton] at h1
            rcases h1 with (rfl | hmem) | rfl
            · rcases adj_mkV_nat_symm hm (by omega) (by omega) _ _ _ _ hadj with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
              · exact absurd h (by decide)
              · rw [ite_eq_left (by omega)] at h; omega
              · rw [ite_eq_left (by omega)] at h; omega
            · rcases (mem_runNeg_iff hm _ _ _ _ _ x).mp hmem with ⟨q, hq1, hq2, rfl⟩
              rcases adj_mkV_nat_symm hm (by omega) (by omega) _ _ _ _ hadj with ⟨h, _, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
              · omega
              · exact Bool.false_ne_true h
              · rw [ite_eq_left (by omega)] at h; omega
            · exact ne_of_block_gap hm (by omega) (by omega) (by omega)
                (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
          · rcases (mem_runPos_iff hm _ _ _ _ _ x).mp h2 with ⟨r, hr1, hr2, rfl⟩
            rcases adj_mkV_nat_symm hm (by omega) (by omega) _ _ _ _ hadj with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · omega
            · by_cases hw : r + 1 < m
              · rw [ite_eq_left hw] at h; omega
              · rw [hlast]; congr 1; omega
            · rw [ite_eq_left (by omega)] at h; omega)
    ⟨P4,
     by simp only [P4, P3, P2, P1, IndPath.snoc, IndPath.cons, IndPath.append_length,
          top, bot, runNeg_length, runPos_length, IndPath.single, List.length_singleton]; omega,
     by exact (IndPath.append_head P3 _ _ _ _).trans
              ((IndPath.append_head P2 _ _ _ _).trans
              ((IndPath.append_head P1 _ _ _ _).trans
              (IndPath.append_head (IndPath.single _) top _ _ _))),
     by exact IndPath.append_last P3 (IndPath.single _) _ _ _,
     by intro v hv
        simp only [P4, P3, P2, P1, IndPath.snoc, IndPath.cons, IndPath.append, IndPath.single,
          List.mem_append, List.mem_singleton] at hv
        rcases hv with (((rfl | hmem) | rfl) | hpos) | rfl
        · exact Or.inl rfl
        · rcases (mem_runNeg_iff hm _ _ _ _ _ v).mp hmem with ⟨q, hq1, hq2, rfl⟩
          exact Or.inr (Or.inr ⟨q, false, false, by omega, by omega, rfl, fun _ => rfl⟩)
        · exact Or.inr (Or.inr ⟨m - s, false, true, by omega, by omega, rfl, fun _ => rfl⟩)
        · rcases (mem_runPos_iff hm _ _ _ _ _ v).mp hpos with ⟨r, hr1, hr2, rfl⟩
          exact Or.inr (Or.inr ⟨r, true, true, by omega, by omega, rfl, fun h => by omega⟩)
        · exact Or.inr (Or.inl rfl)⟩

/-! ### 3. Generic right-turn suffix attachment helpers (`attachSuffRLt`, `attachSuffREqM`) -/

/-- Attach `suffR_lt hm d s` (`d + 3 ≤ s < m`, `d ≥ 2`) to any prefix `P` from `0^{00}` to `(d+1)^{10}`
    inside blocks `[0, d+1]` with `q = 0 → a = false`, `q = d - 1 → b = true`,
    `q = d → a = true ∧ b = true`, `q = d + 1 → a = true ∧ b = false`. -/
private def attachSuffRLt {m : Nat} (hm : m ≥ 3) (d s : Nat) (hd : 2 ≤ d) (hs1 : d + 3 ≤ s) (hs2 : s < m)
    (P : IndPath m hm) (hhead : P.head = mkV m hm 0 false false)
    (hlast : P.last = mkV m hm (d + 1) true false)
    (hmem : ∀ v ∈ P.verts, ∃ q a b, q ≤ d + 1 ∧ v = mkV m hm q a b ∧
      (q = 0 → a = false) ∧
      (q = d - 1 → b = true) ∧
      (q = d → a = true ∧ b = true) ∧
      (q = d + 1 → a = true ∧ b = false)) :
    { Q : IndPath m hm //
      Q.verts.length = P.verts.length + 2 * (s - d) - 1 ∧
      Q.head = mkV m hm 0 false false ∧
      Q.last = mkV m hm d false false } :=
  let S := suffR_lt hm d s (by omega) hs1 hs2
  have hlink : (Gm m hm).adj P.last S.val.head := by
    rw [hlast, S.property.2.1]; exact adj_step_fwd hm (by omega) true false false
  have hdisj : ∀ x ∈ P.verts, ∀ y ∈ S.val.verts, x ≠ y := by
    intro x hx y hy heq
    rcases hmem x hx with ⟨q, a, b, hq, rfl, _, _, hqd, hqd1⟩
    rcases S.property.2.2.2 y hy with ⟨r, c, e, hr1, hr2, rfl, hrd, hrd1, _, _⟩
    have := (mkV_eq_iff hm _ _ _ _ _ _).mp heq
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    rcases this with ⟨rfl, rfl, rfl⟩
    have hqr : q = d ∨ q = d + 1 := by omega
    rcases hqr with rfl | rfl
    · rcases hqd rfl with ⟨rfl, rfl⟩; rcases hrd rfl with ⟨hc, _⟩; exact Bool.false_ne_true hc.symm
    · rcases hqd1 rfl with ⟨rfl, rfl⟩; rcases hrd1 rfl with ⟨hc, _⟩; exact Bool.false_ne_true hc.symm
  have hno_cross : ∀ x ∈ P.verts, ∀ y ∈ S.val.verts,
      (Gm m hm).adj x y → x = P.last ∧ y = S.val.head := by
    intro x hx y hy hadj
    rcases hmem x hx with ⟨q, a, b, hq, rfl, hq0, hqdm, hqd, hqd1⟩
    rcases S.property.2.2.2 y hy with ⟨r, c, e, hr1, hr2, rfl, hrd, hrd1, hrs, hrd2⟩
    rcases adj_mkV_nat_symm hm (by omega) (by omega) _ _ _ _ hadj with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hqr : q = d ∨ q = d + 1 := by omega
      rcases hqr with rfl | rfl
      · rcases hqd rfl with ⟨rfl, rfl⟩; rcases hrd (by omega) with ⟨rfl, _⟩; exact (Bool.false_ne_true h2).elim
      · rcases hqd1 rfl with ⟨rfl, rfl⟩; rcases hrd1 (by omega) with ⟨rfl, _⟩; exact (Bool.false_ne_true h2).elim
    · by_cases hw : q + 1 < m
      · rw [ite_eq_left hw] at h1
        have hq_cases : q = d - 1 ∨ q = d ∨ q = d + 1 := by omega
        rcases hq_cases with hqm | rfl | rfl
        · have hb := hqdm hqm
          have hre : r = d := by omega
          rcases hrd hre with ⟨rfl, _⟩
          rw [hb] at h2; exact (Bool.false_ne_true h2.symm).elim
        · rcases hrd1 (by omega) with ⟨rfl, _⟩
          rcases hqd rfl with ⟨rfl, rfl⟩
          exact (Bool.false_ne_true h2.symm).elim
        · rcases hqd1 rfl with ⟨rfl, rfl⟩
          rcases hrd2 (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩
          · exact ⟨hlast.symm, by rw [show r = d + 2 by omega]; exact S.property.2.1.symm⟩
          · exact (Bool.false_ne_true h2).elim
          · exact (Bool.false_ne_true h2).elim
      · rw [ite_eq_right hw] at h1; omega
    · by_cases hw : r + 1 < m
      · rw [ite_eq_left hw] at h1
        have hrd' : r = d := by omega
        have hqd1' : q = d + 1 := by omega
        rcases hrd hrd' with ⟨_, rfl⟩
        rcases hqd1 hqd1' with ⟨rfl, _⟩
        exact (Bool.false_ne_true h2).elim
      · rw [ite_eq_right hw] at h1
        have hq0' : q = 0 := h1.symm
        have hrs' : r = s := by omega
        rcases hq0 hq0' with rfl
        rcases hrs hrs' with ⟨rfl, rfl⟩
        exact (Bool.false_ne_true h2.symm).elim
  ⟨P.append S.val hlink hdisj hno_cross,
   by rw [IndPath.append_length, S.property.1]; omega,
   by rw [IndPath.append_head, hhead],
   by rw [IndPath.append_last, S.property.2.2.1]⟩

/-- Attach `suffR_eq_m hm d` (`d + 3 ≤ m`, `d ≥ 2`) to any prefix `P` from `0^{00}` to `(d+1)^{10}`
    inside blocks `[0, d+1]` with `q = 0 → a = false ∧ b = false`, `q = 1 → a = false`,
    `q = d - 1 → b = true`, `q = d → a = true ∧ b = true`, `q = d + 1 → a = true ∧ b = false`. -/
private def attachSuffREqM {m : Nat} (hm : m ≥ 3) (d : Nat) (hd : 2 ≤ d) (hdm : d + 3 ≤ m)
    (P : IndPath m hm) (hhead : P.head = mkV m hm 0 false false)
    (hlast : P.last = mkV m hm (d + 1) true false)
    (hmem : ∀ v ∈ P.verts, ∃ q a b, q ≤ d + 1 ∧ v = mkV m hm q a b ∧
      (q = 0 → a = false ∧ b = false) ∧
      (q = 1 → a = false) ∧
      (q = d - 1 → b = true) ∧
      (q = d → a = true ∧ b = true) ∧
      (q = d + 1 → a = true ∧ b = false)) :
    { Q : IndPath m hm //
      Q.verts.length = P.verts.length + 2 * (m - d) - 1 ∧
      Q.head = mkV m hm 0 false false ∧
      Q.last = mkV m hm d false false } :=
  let S := suffR_eq_m hm d hd hdm
  have hlink : (Gm m hm).adj P.last S.val.head := by
    rw [hlast, S.property.2.1]
    split
    · exact adj_step_fwd hm (by omega) true false true
    · exact adj_step_fwd hm (by omega) true false false
  have hdisj : ∀ x ∈ P.verts, ∀ y ∈ S.val.verts, x ≠ y := by
    intro x hx y hy heq
    rcases hmem x hx with ⟨q, a, b, hq, rfl, hq0, _, _, hqd, hqd1⟩
    rcases S.property.2.2.2 y hy with rfl | ⟨r, c, e, hr1, hr2, rfl, hrd, hrd1, _⟩
    · have := (mkV_eq_iff hm _ _ _ _ _ _).mp heq
      rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at this
      rcases this with ⟨rfl, rfl, _⟩
      rcases hq0 rfl with ⟨ha, _⟩; exact Bool.false_ne_true ha.symm
    · have := (mkV_eq_iff hm _ _ _ _ _ _).mp heq
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      rcases this with ⟨rfl, rfl, rfl⟩
      have hqr : q = d ∨ q = d + 1 := by omega
      rcases hqr with rfl | rfl
      · rcases hqd rfl with ⟨rfl, rfl⟩; rcases hrd rfl with ⟨hc, _⟩; exact Bool.false_ne_true hc.symm
      · rcases hqd1 rfl with ⟨rfl, rfl⟩; rcases hrd1 rfl with ⟨hc, _⟩; exact Bool.false_ne_true hc.symm
  have hno_cross : ∀ x ∈ P.verts, ∀ y ∈ S.val.verts,
      (Gm m hm).adj x y → x = P.last ∧ y = S.val.head := by
    intro x hx y hy hadj
    rcases hmem x hx with ⟨q, a, b, hq, rfl, hq0, hq1, hqdm, hqd, hqd1⟩
    rcases S.property.2.2.2 y hy with rfl | ⟨r, c, e, hr1, hr2, rfl, hrd, hrd1, hrm1, hrd2⟩
    · exfalso
      rcases adj_mkV_nat_symm hm (by omega) (by omega) _ _ _ _ hadj with ⟨h1, h2, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩
      · rcases hq0 h1.symm with ⟨ha, _⟩; exact Bool.false_ne_true (ha.symm.trans h2.symm)
      · by_cases hw : q + 1 < m
        · rw [ite_eq_left hw] at h1; omega
        · rw [ite_eq_right hw] at h1; omega
      · rw [ite_eq_left (by omega)] at h1
        rcases hq1 h1.symm with rfl; exact Bool.false_ne_true h2.symm
    · rcases adj_mkV_nat_symm hm (by omega) (by omega) _ _ _ _ hadj with ⟨h1, h2, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hqr : q = d ∨ q = d + 1 := by omega
        rcases hqr with rfl | rfl
        · rcases hqd rfl with ⟨rfl, rfl⟩; rcases hrd (by omega) with ⟨rfl, _⟩; exact (Bool.false_ne_true h2).elim
        · rcases hqd1 rfl with ⟨rfl, rfl⟩; rcases hrd1 (by omega) with ⟨rfl, _⟩; exact (Bool.false_ne_true h2).elim
      · by_cases hw : q + 1 < m
        · rw [ite_eq_left hw] at h1
          have hq_cases : q = d - 1 ∨ q = d ∨ q = d + 1 := by omega
          rcases hq_cases with hqm | rfl | rfl
          · have hb := hqdm hqm
            rcases hrd (by omega) with ⟨rfl, _⟩
            rw [hb] at h2; exact (Bool.false_ne_true h2.symm).elim
          · rcases hrd1 (by omega) with ⟨rfl, _⟩
            rcases hqd rfl with ⟨rfl, rfl⟩
            exact (Bool.false_ne_true h2.symm).elim
          · rcases hqd1 rfl with ⟨rfl, rfl⟩
            rcases hrd2 (by omega) with ⟨hm_ne, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hm_eq, rfl, rfl⟩
            · exact ⟨hlast.symm, by rw [show r = d + 2 by omega, S.property.2.1, ite_eq_right hm_ne]⟩
            · exact (Bool.false_ne_true h2).elim
            · exact ⟨hlast.symm, by rw [show r = d + 2 by omega, S.property.2.1, ite_eq_left hm_eq]⟩
        · rw [ite_eq_right hw] at h1; omega
      · by_cases hw : r + 1 < m
        · rw [ite_eq_left hw] at h1
          rcases hrd (by omega) with ⟨_, rfl⟩
          rcases hqd1 (by omega) with ⟨rfl, _⟩
          exact (Bool.false_ne_true h2).elim
        · rw [ite_eq_right hw] at h1
          have he := hrm1 (by omega)
          rcases hq0 h1.symm with ⟨rfl, _⟩
          rw [he] at h2
          exact (Bool.false_ne_true h2.symm).elim
  ⟨P.append S.val hlink hdisj hno_cross,
   by rw [IndPath.append_length, S.property.1]; omega,
   by rw [IndPath.append_head, hhead],
   by rw [IndPath.append_last, S.property.2.2.1]⟩

/-! ### 4. Case B: Left U-Turn (`even` and `odd` `d`) -/

private theorem caseB_even {t m d : Nat} (ht : t ≥ 4) (hm_lo : t + 1 ≤ m)
    (hd_lo : 2 ≤ d) (hdev : d % 2 = 0) (hgap : 2 * t - 1 - d ≥ 5)
    (hm_ge : m ≥ t + d / 2 + 1) :
    ((Gm m (by omega)).addEdge (mkV m (by omega) 0 false false) (mkV m (by omega) d false false)).HasInducedCycle (2 * t) := by
  have hm3 : m ≥ 3 := by omega
  let s := t - 1 - d / 2
  have hs1 : 1 ≤ s := by omega
  have hs2 : s + 2 ≤ m := by omega
  let L := leftTurn hm3 s hs1 hs2
  let R := runPos hm3 2 (d - 1) false (by omega) ⟨by omega, by omega⟩
  let M := L.val.snoc (mkV m hm3 1 true false)
    (by rw [L.property.2.2.1]; exact adj_step_fwd hm3 (by omega) true true false)
    (by intro hm'
        rcases L.property.2.2.2 _ hm' with heq | heq | ⟨q, a, b, hq1, hq2, heq, _⟩
        · exact mkV_ne_of_lt hm3 (by omega) (by omega) (Or.inl (by omega)) heq
        · exact mkV_ne_of_lt hm3 (by omega) (by omega) (Or.inl (by omega)) heq
        · exact mkV_ne_of_lt hm3 (by omega) (by omega) (Or.inl (by omega)) heq)
    (by intro x hx hadj
        rcases L.property.2.2.2 x hx with rfl | rfl | ⟨q, a, b, hq1, hq2, rfl, _⟩
        · exfalso; rcases adj_mkV_nat_symm hm3 (by omega) (by omega) _ _ _ _ hadj with ⟨h, _, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
          · omega
          · exact Bool.false_ne_true h
          · rw [ite_eq_left (by omega)] at h; omega
        · exact L.property.2.2.1.symm
        · exfalso; exact ne_of_block_gap hm3 (by omega) (by omega) (by omega)
            (by by_cases hw : q + 1 < m
                · rw [ite_eq_left hw]; omega
                · rw [ite_eq_right hw]; omega)
            (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj)
  let Q := M.append R
    (by have hlast : M.last = mkV m hm3 1 true false := IndPath.append_last L.val (IndPath.single _) _ _ _
        rw [hlast, runPos_head]; exact adj_step_fwd hm3 (by omega) true false false)
    (by intro x hx y hy heq
        rcases (mem_runPos_iff hm3 _ _ _ _ _ y).mp hy with ⟨r, hr1, hr2, rfl⟩
        simp only [M, IndPath.snoc, IndPath.append, IndPath.single, List.mem_append, List.mem_singleton] at hx
        rcases hx with hxL | rfl
        · rcases L.property.2.2.2 x hxL with rfl | rfl | ⟨q, a, b, hq1, hq2, rfl, _⟩ <;>
            exact mkV_ne_of_lt hm3 (by omega) (by omega) (Or.inl (by omega)) heq
        · exact mkV_ne_of_lt hm3 (by omega) (by omega) (Or.inl (by omega)) heq)
    (by intro x hx y hy hadj
        have hlast : M.last = mkV m hm3 1 true false := IndPath.append_last L.val (IndPath.single _) _ _ _
        have hhead : R.head = mkV m hm3 2 false false := runPos_head hm3 _ _ _ _ _
        rcases (mem_runPos_iff hm3 _ _ _ _ _ y).mp hy with ⟨r, hr1, hr2, rfl⟩
        simp only [M, IndPath.snoc, IndPath.append, IndPath.single, List.mem_append, List.mem_singleton] at hx
        rcases hx with hxL | rfl
        · exfalso
          rcases L.property.2.2.2 x hxL with rfl | rfl | ⟨q, a, b, hq1, hq2, rfl, _⟩
          · exact ne_of_block_gap hm3 (by omega) (by omega) (by omega)
              (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
          · exact ne_of_block_gap hm3 (by omega) (by omega) (by omega)
              (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
          · exact ne_of_block_gap hm3 (by omega) (by omega) (by omega)
              (by by_cases hw : q + 1 < m
                  · rw [ite_eq_left hw]; omega
                  · rw [ite_eq_right hw]; omega)
              (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
        · rcases adj_mkV_nat_symm hm3 (by omega) (by omega) _ _ _ _ hadj with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · omega
          · rw [ite_eq_left (by omega)] at h; exact ⟨hlast.symm, by rw [hhead]; congr 1; omega⟩
          · rw [ite_eq_left (by omega)] at h; omega)
  exact Q.to_addEdge_cycle
    (by simp only [Q, M, IndPath.snoc, IndPath.append_length, IndPath.single, List.length_singleton,
          L.property.1, R, runPos_length]; omega)
    (by omega)
    (by exact (IndPath.append_head M R _ _ _).trans ((IndPath.append_head L.val _ _ _ _).trans L.property.2.1))
    (by rw [IndPath.append_last, runPos_last]; congr 1; omega)

private theorem caseB_odd {t m d : Nat} (ht : t ≥ 4) (hm_lo : t + 1 ≤ m)
    (hd_lo : 3 ≤ d) (hdodd : d % 2 = 1) (hgap : 2 * t - 1 - d ≥ 5)
    (hm_ge : m ≥ t + d / 2) :
    ((Gm m (by omega)).addEdge (mkV m (by omega) 0 false false) (mkV m (by omega) d false false)).HasInducedCycle (2 * t) := by
  have hm3 : m ≥ 3 := by omega
  let s := t - (d + 5) / 2
  have hs1 : 1 ≤ s := by omega
  have hs2 : s + 2 ≤ m := by omega
  let L := leftTurn hm3 s hs1 hs2
  let M1 := L.val.snoc (mkV m hm3 1 true true)
    (by rw [L.property.2.2.1]; exact adj_step_fwd hm3 (by omega) true true true)
    (by intro hm'
        rcases L.property.2.2.2 _ hm' with heq | heq | ⟨q, a, b, hq1, hq2, heq, _⟩ <;>
          exact mkV_ne_of_lt hm3 (by omega) (by omega) (Or.inl (by omega)) heq)
    (by intro x hx hadj
        rcases L.property.2.2.2 x hx with rfl | rfl | ⟨q, a, b, hq1, hq2, rfl, _⟩
        · exfalso; rcases adj_mkV_nat_symm hm3 (by omega) (by omega) _ _ _ _ hadj with ⟨h, _, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
          · omega
          · exact Bool.false_ne_true h
          · rw [ite_eq_left (by omega)] at h; omega
        · exact L.property.2.2.1.symm
        · exfalso; exact ne_of_block_gap hm3 (by omega) (by omega) (by omega)
            (by by_cases hw : q + 1 < m
                · rw [ite_eq_left hw]; omega
                · rw [ite_eq_right hw]; omega)
            (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj)
  let M2 := M1.snoc (mkV m hm3 2 true true)
    (by have hl : M1.last = mkV m hm3 1 true true := IndPath.append_last L.val (IndPath.single _) _ _ _
        rw [hl]; exact adj_step_fwd hm3 (by omega) true true true)
    (by intro hm'
        simp only [M1, IndPath.snoc, IndPath.append, IndPath.single, List.mem_append, List.mem_singleton] at hm'
        rcases hm' with hxL | heq
        · rcases L.property.2.2.2 _ hxL with heq | heq | ⟨q, a, b, hq1, hq2, heq, _⟩ <;>
            exact mkV_ne_of_lt hm3 (by omega) (by omega) (Or.inl (by omega)) heq
        · exact mkV_ne_of_lt hm3 (by omega) (by omega) (Or.inl (by omega)) heq)
    (by intro x hx hadj
        have hl : M1.last = mkV m hm3 1 true true := IndPath.append_last L.val (IndPath.single _) _ _ _
        simp only [M1, IndPath.snoc, IndPath.append, IndPath.single, List.mem_append, List.mem_singleton] at hx
        rcases hx with hxL | rfl
        · exfalso; rcases L.property.2.2.2 x hxL with rfl | rfl | ⟨q, a, b, hq1, hq2, rfl, _⟩
          · exact ne_of_block_gap hm3 (by omega) (by omega) (by omega)
              (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
          · exact ne_of_block_gap hm3 (by omega) (by omega) (by omega)
              (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
          · exact ne_of_block_gap hm3 (by omega) (by omega) (by omega)
              (by by_cases hw : q + 1 < m
                  · rw [ite_eq_left hw]; omega
                  · rw [ite_eq_right hw]; omega)
              (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
        · exact hl.symm)
  let M3 := M2.snoc (mkV m hm3 3 true true)
    (by have hl : M2.last = mkV m hm3 2 true true := IndPath.append_last M1 (IndPath.single _) _ _ _
        rw [hl]; exact adj_step_fwd hm3 (by omega) true true true)
    (by intro hm'
        simp only [M2, M1, IndPath.snoc, IndPath.append, IndPath.single, List.mem_append, List.mem_singleton] at hm'
        rcases hm' with (hxL | heq) | heq
        · rcases L.property.2.2.2 _ hxL with heq | heq | ⟨q, a, b, hq1, hq2, heq, _⟩ <;>
            exact mkV_ne_of_lt hm3 (by omega) (by omega) (Or.inl (by omega)) heq
        · exact mkV_ne_of_lt hm3 (by omega) (by omega) (Or.inl (by omega)) heq
        · exact mkV_ne_of_lt hm3 (by omega) (by omega) (Or.inl (by omega)) heq)
    (by intro x hx hadj
        have hl : M2.last = mkV m hm3 2 true true := IndPath.append_last M1 (IndPath.single _) _ _ _
        simp only [M2, M1, IndPath.snoc, IndPath.append, IndPath.single, List.mem_append, List.mem_singleton] at hx
        rcases hx with (hxL | rfl) | rfl
        · exfalso; rcases L.property.2.2.2 x hxL with rfl | rfl | ⟨q, a, b, hq1, hq2, rfl, _⟩
          · exact ne_of_block_gap hm3 (by omega) (by omega) (by omega)
              (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
          · exact ne_of_block_gap hm3 (by omega) (by omega) (by omega)
              (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
          · exact ne_of_block_gap hm3 (by omega) (by omega) (by omega)
              (by by_cases hw : q + 1 < m
                  · rw [ite_eq_left hw]; omega
                  · rw [ite_eq_right hw]; omega)
              (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
        · exfalso; exact ne_of_block_gap hm3 (by omega) (by omega) (by omega)
            (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
        · exact hl.symm)
  let M4 := M3.snoc (mkV m hm3 2 false true)
    (by have hl : M3.last = mkV m hm3 3 true true := IndPath.append_last M2 (IndPath.single _) _ _ _
        rw [hl]; exact (Gm m hm3).symm (adj_step_fwd hm3 (i := 2) (by omega) false true true))
    (by intro hm'
        simp only [M3, M2, M1, IndPath.snoc, IndPath.append, IndPath.single, List.mem_append, List.mem_singleton] at hm'
        rcases hm' with ((hxL | heq) | heq) | heq
        · rcases L.property.2.2.2 _ hxL with heq | heq | ⟨q, a, b, hq1, hq2, heq, _⟩ <;>
            exact mkV_ne_of_lt hm3 (by omega) (by omega) (Or.inl (by omega)) heq
        · exact mkV_ne_of_lt hm3 (by omega) (by omega) (Or.inl (by omega)) heq
        · exact mkV_ne_of_lt hm3 (by omega) (by omega) (Or.inr (Or.inl Bool.false_ne_true)) heq
        · exact mkV_ne_of_lt hm3 (by omega) (by omega) (Or.inl (by omega)) heq)
    (by intro x hx hadj
        have hl : M3.last = mkV m hm3 3 true true := IndPath.append_last M2 (IndPath.single _) _ _ _
        simp only [M3, M2, M1, IndPath.snoc, IndPath.append, IndPath.single, List.mem_append, List.mem_singleton] at hx
        rcases hx with ((hxL | rfl) | rfl) | rfl
        · exfalso; rcases L.property.2.2.2 x hxL with rfl | rfl | ⟨q, a, b, hq1, hq2, rfl, _⟩
          · exact ne_of_block_gap hm3 (by omega) (by omega) (by omega)
              (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
          · exact ne_of_block_gap hm3 (by omega) (by omega) (by omega)
              (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
          · exact ne_of_block_gap hm3 (by omega) (by omega) (by omega)
              (by by_cases hw : q + 1 < m
                  · rw [ite_eq_left hw]; omega
                  · rw [ite_eq_right hw]; omega)
              (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
        · exfalso; rcases adj_mkV_nat_symm hm3 (by omega) (by omega) _ _ _ _ hadj with ⟨h, _, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
          · omega
          · exact Bool.false_ne_true h.symm
          · rw [ite_eq_left (by omega)] at h; omega
        · exfalso; rcases adj_mkV_nat_symm hm3 (by omega) (by omega) _ _ _ _ hadj with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact Bool.false_ne_true h
          · rw [ite_eq_left (by omega)] at h; omega
          · rw [ite_eq_left (by omega)] at h; omega
        · exact hl.symm)
  let R := runPos hm3 2 (d - 1) false (by omega) ⟨by omega, by omega⟩
  let Q := M4.append R
    (by have hl : M4.last = mkV m hm3 2 false true := IndPath.append_last M3 (IndPath.single _) _ _ _
        rw [hl, runPos_head]; exact adj_intra hm3 (by omega) false true)
    (by intro x hx y hy heq
        rcases (mem_runPos_iff hm3 _ _ _ _ _ y).mp hy with ⟨r, hr1, hr2, rfl⟩
        simp only [M4, M3, M2, M1, IndPath.snoc, IndPath.append, IndPath.single, List.mem_append, List.mem_singleton] at hx
        rcases hx with (((hxL | rfl) | rfl) | rfl) | rfl
        · rcases L.property.2.2.2 x hxL with rfl | rfl | ⟨q, a, b, hq1, hq2, rfl, _⟩ <;>
            exact mkV_ne_of_lt hm3 (by omega) (by omega) (Or.inl (by omega)) heq
        · exact mkV_ne_of_lt hm3 (by omega) (by omega) (Or.inl (by omega)) heq
        · exact mkV_ne_of_lt hm3 (by omega) (by omega) (Or.inr (Or.inl (Bool.false_ne_true ·.symm))) heq
        · exact mkV_ne_of_lt hm3 (by omega) (by omega) (Or.inr (Or.inl (Bool.false_ne_true ·.symm))) heq
        · exact mkV_ne_of_lt hm3 (by omega) (by omega) (Or.inr (Or.inr (Bool.false_ne_true ·.symm))) heq)
    (by intro x hx y hy hadj
        have hl : M4.last = mkV m hm3 2 false true := IndPath.append_last M3 (IndPath.single _) _ _ _
        have hh : R.head = mkV m hm3 2 false false := runPos_head hm3 _ _ _ _ _
        rcases (mem_runPos_iff hm3 _ _ _ _ _ y).mp hy with ⟨r, hr1, hr2, rfl⟩
        simp only [M4, M3, M2, M1, IndPath.snoc, IndPath.append, IndPath.single, List.mem_append, List.mem_singleton] at hx
        rcases hx with (((hxL | rfl) | rfl) | rfl) | rfl
        · exfalso; rcases L.property.2.2.2 x hxL with rfl | rfl | ⟨q, a, b, hq1, hq2, rfl, _⟩
          · exact ne_of_block_gap hm3 (by omega) (by omega) (by omega)
              (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
          · exact ne_of_block_gap hm3 (by omega) (by omega) (by omega)
              (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
          · exact ne_of_block_gap hm3 (by omega) (by omega) (by omega)
              (by by_cases hw : q + 1 < m
                  · rw [ite_eq_left hw]; omega
                  · rw [ite_eq_right hw]; omega)
              (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
        · exfalso; rcases adj_mkV_nat_symm hm3 (by omega) (by omega) _ _ _ _ hadj with ⟨h, _, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
          · omega
          · exact Bool.false_ne_true h.symm
          · rw [ite_eq_left (by omega)] at h; omega
        · exfalso; rcases adj_mkV_nat_symm hm3 (by omega) (by omega) _ _ _ _ hadj with ⟨_, h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
          · exact Bool.false_ne_true h
          · exact Bool.false_ne_true h.symm
          · exact Bool.false_ne_true h
        · exfalso; rcases adj_mkV_nat_symm hm3 (by omega) (by omega) _ _ _ _ hadj with ⟨_, h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
          · exact Bool.false_ne_true h
          · exact Bool.false_ne_true h.symm
          · exact Bool.false_ne_true h
        · rcases adj_mkV_nat_symm hm3 (by omega) (by omega) _ _ _ _ hadj with ⟨h, _, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
          · exact ⟨hl.symm, by rw [hh]; congr 1⟩
          · exact (Bool.false_ne_true h.symm).elim
          · by_cases hw : r + 1 < m
            · rw [ite_eq_left hw] at h; omega
            · rw [ite_eq_right hw] at h; omega)
  exact Q.to_addEdge_cycle
    (by simp only [Q, M4, M3, M2, M1, IndPath.snoc, IndPath.append_length, IndPath.single,
          List.length_singleton, L.property.1, R, runPos_length]; omega)
    (by omega)
    (by exact (IndPath.append_head M4 R _ _ _).trans
              ((IndPath.append_head M3 _ _ _ _).trans
              ((IndPath.append_head M2 _ _ _ _).trans
              ((IndPath.append_head M1 _ _ _ _).trans
              ((IndPath.append_head L.val _ _ _ _).trans L.property.2.1)))))
    (by rw [IndPath.append_last, runPos_last]; congr 1; omega)

/-! ### 5. Fast `isInducedPath_of_lt` tactic for Case A & exception `(6, 8, 4)` -/

/-- Helper: verify a concrete `IndPath` from a fixed list of vertices via `no_wrap` arithmetic. -/
private theorem mk_case_ne {m : Nat} (hm : m ≥ 3) {i j : Nat} (hi : i < m) (hj : j < m)
    {a b c d : Bool} (h : i ≠ j ∨ a ≠ c ∨ b ≠ d) :
    mkV m hm i a b ≠ mkV m hm j c d := mkV_ne_of_lt hm hi hj h

private theorem not_adj_bool {m : Nat} (hm : m ≥ 3) {i j : Nat} (hi : i < m) (hj : j < m)
    (a b c d : Bool)
    (h1 : j = i → c = a → d = !b → False)
    (h2 : (if i + 1 < m then i + 1 else 0) = j → b = c → False)
    (h3 : (if j + 1 < m then j + 1 else 0) = i → d = a → False) :
    ¬ (Gm m hm).adj (mkV m hm i a b) (mkV m hm j c d) := by
  rw [adj_mkV_nat_iff hm hi hj]
  rintro (⟨e1, e2, e3⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩)
  · exact h1 e1 e2 e3
  · exact h2 e1 e2
  · exact h3 e1 e2

/-- Helper: build `IndPath` from `v₀ :: v₁ :: ... :: v_{k-1}` when `k` is concrete (`Fin k`),
    using a `Bool` decidable `ne` + `adj` checker over `Fin k`. -/
private def mkFinPath {m k : Nat} (hm : m ≥ 3) (hk : 1 ≤ k) (f : Fin k → GmV m)
    (hinj : ∀ i j : Fin k, i.val < j.val → f i ≠ f j)
    (hadj : ∀ i j : Fin k, i.val < j.val → ((Gm m hm).adj (f i) (f j) ↔ i.val + 1 = j.val)) :
    { P : IndPath m hm //
      P.verts.length = k ∧
      P.head = f ⟨0, by omega⟩ ∧
      P.last = f ⟨k - 1, by omega⟩ ∧
      ∀ v ∈ P.verts, ∃ i : Fin k, v = f i } :=
  let verts := (List.range k).map (fun j => if h : j < k then f ⟨j, h⟩ else f ⟨0, by omega⟩)
  have hlen : verts.length = k := by simp [verts]
  have hget : ∀ i (hi : i < verts.length), verts[i] = f ⟨i, by omega⟩ := fun i hi => by
    simp only [verts, List.getElem_map, List.getElem_range]
    exact dite_eq_left (by omega)
  let P : IndPath m hm :=
    { verts := verts
      ne_nil := by intro h; rw [h] at hlen; simp at hlen; omega
      nodup := by
        rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
        intro i j hi hj hlt heq
        rw [hget i hi, hget j hj] at heq
        exact hinj ⟨i, by omega⟩ ⟨j, by omega⟩ hlt heq
      adj_iff := by
        intro i j hi hj
        rw [hget i hi, hget j hj]
        rcases Nat.lt_trichotomy i j with hlt | heq | hgt
        · rw [hadj ⟨i, by omega⟩ ⟨j, by omega⟩ hlt]
          exact ⟨fun h => Or.inl h, fun h => by rcases h with h | h <;> omega⟩
        · subst heq
          exact ⟨fun h => ((Gm m hm).loopless _ h).elim, fun h => by omega⟩
        · constructor
          · intro h
            have h1 := (hadj ⟨j, by omega⟩ ⟨i, by omega⟩ hgt).mp ((Gm m hm).symm h)
            exact Or.inr h1
          · intro h
            exact (Gm m hm).symm ((hadj ⟨j, by omega⟩ ⟨i, by omega⟩ hgt).mpr (by rcases h with h | h <;> omega)) }
  ⟨P, hlen,
   by simp only [IndPath.head, P]; rw [hget 0 (by omega)],
   by simp only [IndPath.last, P, hlen]; rw [hget (k - 1) (by omega)],
   by intro v hv
      rcases List.getElem_of_mem hv with ⟨i, hi, rfl⟩
      exact ⟨⟨i, by dsimp only [P] at hi; omega⟩, hget i hi⟩⟩

/-- Boolean adjacency predicate for non-wrapping block indices (`i + 1 < m`, `j + 1 < m`). -/
private def smallAdjBool (u w : Nat × Bool × Bool) : Bool :=
  (u.1 == w.1 && u.2.1 == w.2.1 && u.2.2 == !w.2.2) ||
  (u.1 + 1 == w.1 && u.2.2 == w.2.1) ||
  (w.1 + 1 == u.1 && w.2.2 == u.2.1)

private def checkSmall (vs : List (Nat × Bool × Bool)) : Bool :=
  (List.range vs.length).all fun i =>
    (List.range vs.length).all fun j =>
      if i < j then
        let u := vs.getD i (0, false, false)
        let w := vs.getD j (0, false, false)
        (u != w) && (smallAdjBool u w == (i + 1 == j))
      else true

private theorem smallAdjBool_iff {m : Nat} (hm : m ≥ 3) (base : Nat) (u w : Nat × Bool × Bool)
    (hu : base + u.1 + 1 < m) (hw : base + w.1 + 1 < m) :
    (Gm m hm).adj (mkV m hm (base + u.1) u.2.1 u.2.2) (mkV m hm (base + w.1) w.2.1 w.2.2) ↔
      smallAdjBool u w = true := by
  rw [adj_mkV_small_iff hm hu hw]
  simp only [smallAdjBool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  have bnot_symm : ∀ a b : Bool, a = !b ↔ b = !a := by decide
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl (Or.inl ⟨⟨by omega, h2.symm⟩, (bnot_symm _ _).mp h3⟩)
    · exact Or.inl (Or.inr ⟨by omega, h2⟩)
    · exact Or.inr ⟨by omega, h2⟩
  · rintro ((⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · exact Or.inl ⟨by omega, h2.symm, (bnot_symm _ _).mp h3⟩
    · exact Or.inr (Or.inl ⟨by omega, h2⟩)
    · exact Or.inr (Or.inr ⟨by omega, h2⟩)

/-- Build an `IndPath` from a concrete list of relative block-coordinates `vs`,
    discharged in one `by decide` via `checkSmall`. -/
private def mkSmallPath {m : Nat} (hm : m ≥ 3) (base : Nat) (vs : List (Nat × Bool × Bool))
    (hne : vs.length ≥ 1)
    (hmax : ∀ v ∈ vs, base + v.1 + 1 < m)
    (hchk : checkSmall vs = true) :
    { P : IndPath m hm //
      P.verts.length = vs.length ∧
      P.head = mkV m hm (base + (vs.getD 0 (0, false, false)).1)
                        (vs.getD 0 (0, false, false)).2.1
                        (vs.getD 0 (0, false, false)).2.2 ∧
      P.last = mkV m hm (base + (vs.getD (vs.length - 1) (0, false, false)).1)
                        (vs.getD (vs.length - 1) (0, false, false)).2.1
                        (vs.getD (vs.length - 1) (0, false, false)).2.2 ∧
      ∀ v ∈ P.verts, ∃ u ∈ vs, v = mkV m hm (base + u.1) u.2.1 u.2.2 } :=
  let getV : Nat → GmV m := fun i =>
    let u := vs.getD i (0, false, false)
    mkV m hm (base + u.1) u.2.1 u.2.2
  let f : Fin vs.length → GmV m := fun i => getV i.val
  have hmem_getD : ∀ i, i < vs.length → vs.getD i (0, false, false) ∈ vs := fun i hi => by
    have : vs.getD i (0, false, false) = vs[i]'hi := by simp [List.getD, hi]
    rw [this]; exact List.getElem_mem hi
  have hpair : ∀ i j, i < vs.length → j < vs.length → i < j →
      let u := vs.getD i (0, false, false)
      let w := vs.getD j (0, false, false)
      u ≠ w ∧ (smallAdjBool u w = true ↔ i + 1 = j) := by
    intro i j hi hj hlt
    have h1 := (List.all_eq_true.mp hchk) i (List.mem_range.mpr hi)
    have h2 := (List.all_eq_true.mp h1) j (List.mem_range.mpr hj)
    simp only [hlt, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h2
    refine ⟨h2.1, ?_⟩
    rw [h2.2]; exact beq_iff_eq
  let R := mkFinPath hm hne f
    (by intro i j hlt
        have hp := (hpair i.val j.val i.isLt j.isLt hlt).1
        have hu := hmax _ (hmem_getD i.val i.isLt)
        have hw := hmax _ (hmem_getD j.val j.isLt)
        intro heq
        apply hp
        rcases (mkV_eq_iff hm _ _ _ _ _ _).mp heq with ⟨h1, h2, h3⟩
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
        cases u_eq : vs.getD i.val (0, false, false) with
        | mk i1 ib1 =>
          cases ib1 with
          | mk ia ib =>
            cases w_eq : vs.getD j.val (0, false, false) with
            | mk j1 jb1 =>
              cases jb1 with
              | mk jc jd =>
                simp only [u_eq, w_eq] at h1 h2 h3
                have : i1 = j1 := by omega
                subst this; subst h2; subst h3; rfl)
    (by intro i j hlt
        have hp := (hpair i.val j.val i.isLt j.isLt hlt).2
        have hu := hmax _ (hmem_getD i.val i.isLt)
        have hw := hmax _ (hmem_getD j.val j.isLt)
        exact (smallAdjBool_iff hm base _ _ hu hw).trans hp)
  ⟨R.val, R.property.1, R.property.2.1, R.property.2.2.1, by
    intro v hv
    rcases R.property.2.2.2 v hv with ⟨i, rfl⟩
    exact ⟨vs.getD i.val (0, false, false), hmem_getD i.val i.isLt, rfl⟩⟩

/-- Boolean adjacency predicate modulo `m` (for concrete ring sizes like `exception_6_8_4`). -/
private def modAdjBool (m : Nat) (u w : Nat × Bool × Bool) : Bool :=
  (u.1 == w.1 && u.2.1 == w.2.1 && u.2.2 == !w.2.2) ||
  (((u.1 + 1) % m) == w.1 && u.2.2 == w.2.1) ||
  (((w.1 + 1) % m) == u.1 && w.2.2 == u.2.1)

private def checkMod (m : Nat) (vs : List (Nat × Bool × Bool)) : Bool :=
  (List.range vs.length).all fun i =>
    (List.range vs.length).all fun j =>
      if i < j then
        let u := vs.getD i (0, false, false)
        let w := vs.getD j (0, false, false)
        (u != w) && (modAdjBool m u w == (i + 1 == j))
      else true

private def mkModPath {m : Nat} (hm : m ≥ 3) (vs : List (Nat × Bool × Bool))
    (hne : vs.length ≥ 1)
    (hmax : ∀ v ∈ vs, v.1 < m)
    (hchk : checkMod m vs = true) :
    { P : IndPath m hm //
      P.verts.length = vs.length ∧
      P.head = mkV m hm (vs.getD 0 (0, false, false)).1
                        (vs.getD 0 (0, false, false)).2.1
                        (vs.getD 0 (0, false, false)).2.2 ∧
      P.last = mkV m hm (vs.getD (vs.length - 1) (0, false, false)).1
                        (vs.getD (vs.length - 1) (0, false, false)).2.1
                        (vs.getD (vs.length - 1) (0, false, false)).2.2 } :=
  let f : Fin vs.length → GmV m := fun i =>
    let u := vs.getD i.val (0, false, false)
    mkV m hm u.1 u.2.1 u.2.2
  have hmem_getD : ∀ i, i < vs.length → vs.getD i (0, false, false) ∈ vs := fun i hi => by
    have : vs.getD i (0, false, false) = vs[i]'hi := by simp [List.getD, hi]
    rw [this]; exact List.getElem_mem hi
  have hpair : ∀ i j, i < vs.length → j < vs.length → i < j →
      let u := vs.getD i (0, false, false)
      let w := vs.getD j (0, false, false)
      u ≠ w ∧ (modAdjBool m u w = true ↔ i + 1 = j) := by
    intro i j hi hj hlt
    have h1 := (List.all_eq_true.mp hchk) i (List.mem_range.mpr hi)
    have h2 := (List.all_eq_true.mp h1) j (List.mem_range.mpr hj)
    simp only [hlt, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h2
    refine ⟨h2.1, ?_⟩
    rw [h2.2]; exact beq_iff_eq
  let R := mkFinPath hm hne f
    (by intro i j hlt
        have hp := (hpair i.val j.val i.isLt j.isLt hlt).1
        have hu := hmax _ (hmem_getD i.val i.isLt)
        have hw := hmax _ (hmem_getD j.val j.isLt)
        intro heq; apply hp
        rcases (mkV_eq_iff hm _ _ _ _ _ _).mp heq with ⟨h1, h2, h3⟩
        rw [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hw] at h1
        cases u_eq : vs.getD i.val (0, false, false) with
        | mk i1 ib1 =>
          cases ib1 with
          | mk ia ib =>
            cases w_eq : vs.getD j.val (0, false, false) with
            | mk j1 jb1 =>
              cases jb1 with
              | mk jc jd =>
                simp only [u_eq, w_eq] at h1 h2 h3
                subst h1; subst h2; subst h3; rfl)
    (by intro i j hlt
        have hp := (hpair i.val j.val i.isLt j.isLt hlt).2
        have hu := hmax _ (hmem_getD i.val i.isLt)
        have hw := hmax _ (hmem_getD j.val j.isLt)
        rw [adj_mkV_nat_iff hm hu hw]
        have hstep : ∀ x, x < m → (if x + 1 < m then x + 1 else 0) = (x + 1) % m := fun x hx => by
          by_cases h : x + 1 < m
          · rw [ite_eq_left h, Nat.mod_eq_of_lt h]
          · rw [ite_eq_right h, show x + 1 = m by omega, Nat.mod_self]
        rw [hstep _ hu, hstep _ hw]
        have hiff : ((vs.getD j.val (0, false, false)).1 = (vs.getD i.val (0, false, false)).1 ∧
            (vs.getD j.val (0, false, false)).2.1 = (vs.getD i.val (0, false, false)).2.1 ∧
            (vs.getD j.val (0, false, false)).2.2 = !(vs.getD i.val (0, false, false)).2.2 ∨
            ((vs.getD i.val (0, false, false)).1 + 1) % m = (vs.getD j.val (0, false, false)).1 ∧
            (vs.getD i.val (0, false, false)).2.2 = (vs.getD j.val (0, false, false)).2.1 ∨
            ((vs.getD j.val (0, false, false)).1 + 1) % m = (vs.getD i.val (0, false, false)).1 ∧
            (vs.getD j.val (0, false, false)).2.2 = (vs.getD i.val (0, false, false)).2.1) ↔
            modAdjBool m (vs.getD i.val (0, false, false)) (vs.getD j.val (0, false, false)) = true := by
          simp only [modAdjBool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
          have bnot_symm : ∀ a b : Bool, a = !b ↔ b = !a := by decide
          constructor
          · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact Or.inl (Or.inl ⟨⟨h1.symm, h2.symm⟩, (bnot_symm _ _).mp h3⟩)
            · exact Or.inl (Or.inr ⟨h1, h2⟩)
            · exact Or.inr ⟨h1, h2⟩
          · rintro ((⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
            · exact Or.inl ⟨h1.symm, h2.symm, (bnot_symm _ _).mp h3⟩
            · exact Or.inr (Or.inl ⟨h1, h2⟩)
            · exact Or.inr (Or.inr ⟨h1, h2⟩)
        exact hiff.trans hp)
  ⟨R.val, R.property.1, R.property.2.1, R.property.2.2.1⟩

/-- Fast reusable prefix helper: `0^{00}, 0^{01}, 1^{10}` (3 vertices, blocks `[0, 1]`). -/
private def open001 {m : Nat} (hm : m ≥ 3) :
    { P : IndPath m hm //
      P.verts.length = 3 ∧
      P.head = mkV m hm 0 false false ∧
      P.last = mkV m hm 1 true false ∧
      ∀ v ∈ P.verts, v = mkV m hm 0 false false ∨ v = mkV m hm 0 false true ∨ v = mkV m hm 1 true false } :=
  let P0 := IndPath.single (m := m) (hm := hm) (mkV m hm 0 false false)
  let P1 := P0.snoc (mkV m hm 0 false true) (adj_intra hm (by omega) false false)
    (by simp [P0, IndPath.single]; exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inr (Or.inr (Bool.false_ne_true ·.symm))))
    (by intro x hx _; simpa [P0, IndPath.single, IndPath.last] using hx)
  let P2 := P1.snoc (mkV m hm 1 true false)
    (adj_step_fwd hm (i := 0) (by omega) false true false)
    (by simp [P1, P0, IndPath.snoc, IndPath.append, IndPath.single]
        exact ⟨mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)),
               mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega))⟩)
    (by intro x hx hadj
        simp [P1, P0, IndPath.snoc, IndPath.append, IndPath.single, IndPath.last] at hx ⊢
        rcases hx with rfl | rfl
        · exfalso; rcases adj_mkV_nat_symm hm (by omega) (by omega) _ _ _ _ hadj with ⟨h, _, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
          · omega
          · exact Bool.false_ne_true h
          · rw [ite_eq_left (by omega)] at h; omega
        · rfl)
  ⟨P2, rfl, rfl, rfl, by
    intro v hv
    simp [P2, P1, P0, IndPath.snoc, IndPath.append, IndPath.single] at hv
    rcases hv with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)⟩

/-- Fast reusable 4-vertex tail: `(d-1)^{01}, d^{10}, (d+1)^{00}, d^{00}` (`2 ≤ d`, `d + 1 < m`, `m ≥ 5`). -/
private def tailPlus2 {m : Nat} (hm : m ≥ 3) (hm5 : m ≥ 5) (d : Nat) (hd : 2 ≤ d) (hdm : d + 1 < m) :
    { P : IndPath m hm //
      P.verts.length = 4 ∧
      P.head = mkV m hm (d - 1) false true ∧
      P.last = mkV m hm d false false ∧
      ∀ v ∈ P.verts,
        v = mkV m hm (d - 1) false true ∨ v = mkV m hm d true false ∨
        v = mkV m hm (d + 1) false false ∨ v = mkV m hm d false false } :=
  let P0 := IndPath.single (m := m) (hm := hm) (mkV m hm (d - 1) false true)
  let P1 := P0.snoc (mkV m hm d true false)
    (by have h := adj_step_fwd hm (i := d - 1) (by omega) false true false
        rwa [show d - 1 + 1 = d by omega] at h)
    (by simp [P0, IndPath.single]; exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)))
    (by intro x hx _; simpa [P0, IndPath.single, IndPath.last] using hx)
  let P2 := P1.snoc (mkV m hm (d + 1) false false)
    (adj_step_fwd hm (i := d) (by omega) true false false)
    (by simp [P1, P0, IndPath.snoc, IndPath.append, IndPath.single]
        exact ⟨mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)),
               mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega))⟩)
    (by intro x hx hadj
        simp [P1, P0, IndPath.snoc, IndPath.append, IndPath.single, IndPath.last] at hx ⊢
        rcases hx with rfl | rfl
        · exfalso; exact ne_of_block_gap hm (by omega) (by omega) (by omega)
            (by rw [ite_eq_left (by omega)]; omega)
            (by by_cases hw : d + 1 + 1 < m
                · rw [ite_eq_left hw]; omega
                · rw [ite_eq_right hw]; omega) _ _ _ _ hadj
        · rfl)
  let P3 := P2.snoc (mkV m hm d false false)
    ((Gm m hm).symm (adj_step_fwd hm (i := d) (by omega) false false false))
    (by simp [P2, P1, P0, IndPath.snoc, IndPath.append, IndPath.single]
        exact ⟨mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)),
               mkV_ne_of_lt hm (by omega) (by omega) (Or.inr (Or.inl Bool.false_ne_true)),
               mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega))⟩)
    (by intro x hx hadj
        simp [P2, P1, P0, IndPath.snoc, IndPath.append, IndPath.single, IndPath.last] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · exfalso; rcases adj_mkV_nat_symm hm (by omega) (by omega) _ _ _ _ hadj with ⟨h, _, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
          · omega
          · exact Bool.false_ne_true h.symm
          · rw [ite_eq_left (by omega)] at h; omega
        · exfalso; rcases adj_mkV_nat_symm hm (by omega) (by omega) _ _ _ _ hadj with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact Bool.false_ne_true h
          · rw [ite_eq_left (by omega)] at h; omega
          · rw [ite_eq_left (by omega)] at h; omega
        · rfl)
  ⟨P3, rfl, rfl, rfl, by
    intro v hv
    simp [P3, P2, P1, P0, IndPath.snoc, IndPath.append, IndPath.single] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))⟩

/-- Fast reusable 9-vertex opening gadget (`Δ = 4, 6`):
    `0^{00}, 0^{01}, 1^{10}, 2^{00}, 3^{00}, 2^{10}, 2^{11}, 3^{11}, 4^{10}` (`m ≥ 7`). -/
private def open9 {m : Nat} (hm : m ≥ 3) (hm7 : m ≥ 7) :
    { P : IndPath m hm //
      P.verts.length = 9 ∧
      P.head = mkV m hm 0 false false ∧
      P.last = mkV m hm 4 true false ∧
      ∀ v ∈ P.verts,
        v = mkV m hm 0 false false ∨ v = mkV m hm 0 false true ∨
        v = mkV m hm 1 true false ∨ v = mkV m hm 2 false false ∨
        v = mkV m hm 3 false false ∨ v = mkV m hm 2 true false ∨
        v = mkV m hm 2 true true ∨ v = mkV m hm 3 true true ∨
        v = mkV m hm 4 true false } :=
  let vs : List (Nat × Bool × Bool) :=
    [(0, false, false), (0, false, true), (1, true, false), (2, false, false),
     (3, false, false), (2, true, false), (2, true, true), (3, true, true), (4, true, false)]
  let R := mkSmallPath hm 0 vs (by decide)
    (by intro v hv; simp [vs] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    (by decide)
  ⟨R.val, R.property.1, R.property.2.1, R.property.2.2.1, by
    intro v hv
    rcases R.property.2.2.2 v hv with ⟨u, hu, rfl⟩
    simp [vs] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp⟩

/-! ### 6. Case A: Small Gap (`0 ≤ Δ ≤ 6`) and finite exception `(6, 8, 4)` -/

/-- Helper to attach `open001` (`[0, 1]`, ending `1^{10}`) to a `runPos` starting at `2^{00}`. -/
private def open001_run {m : Nat} (hm : m ≥ 3) (len : Nat) (hlen : 1 ≤ len) (hb : 2 + len < m) :
    { P : IndPath m hm //
      P.verts.length = len + 3 ∧
      P.head = mkV m hm 0 false false ∧
      P.last = mkV m hm (1 + len) false false ∧
      ∀ v ∈ P.verts,
        v = mkV m hm 0 false false ∨ v = mkV m hm 0 false true ∨
        v = mkV m hm 1 true false ∨ (∃ q, 2 ≤ q ∧ q < 2 + len ∧ v = mkV m hm q false false) } :=
  let O := open001 hm
  let R := runPos hm 2 len false hlen ⟨by omega, by omega⟩
  have hlink : (Gm m hm).adj O.val.last R.head := by
    rw [O.property.2.2.1, runPos_head]; exact adj_step_fwd hm (by omega) true false false
  have hdisj : ∀ x ∈ O.val.verts, ∀ y ∈ R.verts, x ≠ y := by
    intro x hx y hy heq
    rcases (mem_runPos_iff hm _ _ _ _ _ y).mp hy with ⟨q, hq1, hq2, rfl⟩
    rcases O.property.2.2.2 x hx with rfl | rfl | rfl <;>
      exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)) heq
  have hno_cross : ∀ x ∈ O.val.verts, ∀ y ∈ R.verts, (Gm m hm).adj x y → x = O.val.last ∧ y = R.head := by
    intro x hx y hy hadj
    rcases (mem_runPos_iff hm _ _ _ _ _ y).mp hy with ⟨q, hq1, hq2, rfl⟩
    rcases O.property.2.2.2 x hx with rfl | rfl | rfl
    · exfalso; exact ne_of_block_gap hm (by omega) (by omega) (by omega)
        (by rw [ite_eq_left (by omega)]; omega)
        (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
    · exfalso; exact ne_of_block_gap hm (by omega) (by omega) (by omega)
        (by rw [ite_eq_left (by omega)]; omega)
        (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
    · rcases adj_mkV_nat_symm hm (by omega) (by omega) _ _ _ _ hadj with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · omega
      · rw [ite_eq_left (by omega)] at h; exact ⟨O.property.2.2.1.symm, by rw [runPos_head]; congr 1; omega⟩
      · rw [ite_eq_left (by omega)] at h; omega
  ⟨O.val.append R hlink hdisj hno_cross,
   by rw [IndPath.append_length, O.property.1, runPos_length]; omega,
   by rw [IndPath.append_head, O.property.2.1],
   by rw [IndPath.append_last, runPos_last]; congr 1; omega,
   by intro v hv
      rcases (IndPath.mem_append_iff _ _ _ _ _ v).mp hv with h1 | h2
      · rcases O.property.2.2.2 v h1 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · rcases (mem_runPos_iff hm _ _ _ _ _ v).mp h2 with ⟨q, hq1, hq2, rfl⟩
        exact Or.inr (Or.inr (Or.inr ⟨q, hq1, hq2, rfl⟩))⟩

/-- Helper to attach `open9` (`[0, 4]`, ending `4^{10}`) to a `runPos` starting at `5^{00}`. -/
private def open9_run {m : Nat} (hm : m ≥ 3) (hm7 : m ≥ 7) (len : Nat) (hlen : 1 ≤ len) (hb : 5 + len < m) :
    { P : IndPath m hm //
      P.verts.length = len + 9 ∧
      P.head = mkV m hm 0 false false ∧
      P.last = mkV m hm (4 + len) false false ∧
      ∀ v ∈ P.verts,
        (∃ q a b, q ≤ 4 ∧ v = mkV m hm q a b ∧ (q = 4 → a = true ∧ b = false) ∧ (q = 0 → a = false)) ∨
        (∃ q, 5 ≤ q ∧ q < 5 + len ∧ v = mkV m hm q false false) } :=
  let O := open9 hm hm7
  let R := runPos hm 5 len false hlen ⟨by omega, by omega⟩
  have hO_bound : ∀ v ∈ O.val.verts, ∃ q a b, q ≤ 4 ∧ v = mkV m hm q a b ∧
      (q = 4 → a = true ∧ b = false) ∧ (q = 0 → a = false) := fun v hv => by
    rcases O.property.2.2.2 v hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, false, false, by omega, rfl, fun h => by omega, fun _ => rfl⟩
    · exact ⟨0, false, true, by omega, rfl, fun h => by omega, fun _ => rfl⟩
    · exact ⟨1, true, false, by omega, rfl, fun h => by omega, fun h => by omega⟩
    · exact ⟨2, false, false, by omega, rfl, fun h => by omega, fun h => by omega⟩
    · exact ⟨3, false, false, by omega, rfl, fun h => by omega, fun h => by omega⟩
    · exact ⟨2, true, false, by omega, rfl, fun h => by omega, fun h => by omega⟩
    · exact ⟨2, true, true, by omega, rfl, fun h => by omega, fun h => by omega⟩
    · exact ⟨3, true, true, by omega, rfl, fun h => by omega, fun h => by omega⟩
    · exact ⟨4, true, false, by omega, rfl, fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩
  have hlink : (Gm m hm).adj O.val.last R.head := by
    rw [O.property.2.2.1, runPos_head]; exact adj_step_fwd hm (by omega) true false false
  have hdisj : ∀ x ∈ O.val.verts, ∀ y ∈ R.verts, x ≠ y := by
    intro x hx y hy heq
    rcases hO_bound x hx with ⟨q, a, b, hq, rfl, _, _⟩
    rcases (mem_runPos_iff hm _ _ _ _ _ y).mp hy with ⟨r, hr1, hr2, rfl⟩
    exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)) heq
  have hno_cross : ∀ x ∈ O.val.verts, ∀ y ∈ R.verts, (Gm m hm).adj x y → x = O.val.last ∧ y = R.head := by
    intro x hx y hy hadj
    rcases hO_bound x hx with ⟨q, a, b, hq, rfl, hq4, hq0⟩
    rcases (mem_runPos_iff hm _ _ _ _ _ y).mp hy with ⟨r, hr1, hr2, rfl⟩
    rcases adj_mkV_nat_symm hm (by omega) (by omega) _ _ _ _ hadj with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, h2⟩
    · omega
    · rw [ite_eq_left (by omega)] at h
      have hq_eq : q = 4 := by omega
      subst hq_eq
      rcases hq4 rfl with ⟨rfl, rfl⟩
      exact ⟨O.property.2.2.1.symm, by rw [runPos_head]; congr 1; omega⟩
    · rw [ite_eq_left (by omega)] at h; omega
  ⟨O.val.append R hlink hdisj hno_cross,
   by rw [IndPath.append_length, O.property.1, runPos_length]; omega,
   by rw [IndPath.append_head, O.property.2.1],
   by rw [IndPath.append_last, runPos_last]; congr 1; omega,
   by intro v hv
      rcases (IndPath.mem_append_iff _ _ _ _ _ v).mp hv with h1 | h2
      · exact Or.inl (hO_bound v h1)
      · exact Or.inr ((mem_runPos_iff hm _ _ _ _ _ v).mp h2)⟩

/-- Helper to attach `tailPlus2` (`d-1, d, d+1`) to any path ending at `(d-2)^{00}` inside `[0, d-2]`,
    with `q = d - 2 → b = false`, `q = 0 → a = false`. -/
private def attachTailPlus2 {m : Nat} (hm : m ≥ 3) (hm5 : m ≥ 5) (d : Nat) (hd : 3 ≤ d) (hdm : d + 2 < m)
    (P : IndPath m hm) (hhead : P.head = mkV m hm 0 false false)
    (hlast : P.last = mkV m hm (d - 2) false false)
    (hmem : ∀ v ∈ P.verts, ∃ q a b, q ≤ d - 2 ∧ v = mkV m hm q a b ∧
      (q = d - 2 → a = false ∧ b = false) ∧ (q = 0 → a = false)) :
    { Q : IndPath m hm //
      Q.verts.length = P.verts.length + 4 ∧
      Q.head = mkV m hm 0 false false ∧
      Q.last = mkV m hm d false false } :=
  let T := tailPlus2 hm hm5 d (by omega) (by omega)
  have hlink : (Gm m hm).adj P.last T.val.head := by
    rw [hlast, T.property.2.1]
    have h := adj_step_fwd hm (i := d - 2) (by omega) false false true
    rwa [show d - 2 + 1 = d - 1 by omega] at h
  have hdisj : ∀ x ∈ P.verts, ∀ y ∈ T.val.verts, x ≠ y := by
    intro x hx y hy heq
    rcases hmem x hx with ⟨q, a, b, hq, rfl, _, _⟩
    rcases T.property.2.2.2 y hy with rfl | rfl | rfl | rfl <;>
      exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)) heq
  have hno_cross : ∀ x ∈ P.verts, ∀ y ∈ T.val.verts, (Gm m hm).adj x y → x = P.last ∧ y = T.val.head := by
    intro x hx y hy hadj
    rcases hmem x hx with ⟨q, a, b, hq, rfl, hql, hq0⟩
    rcases T.property.2.2.2 y hy with rfl | rfl | rfl | rfl
    · rcases adj_mkV_nat_symm hm (by omega) (by omega) _ _ _ _ hadj with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · omega
      · rw [ite_eq_left (by omega)] at h
        have hq_eq : q = d - 2 := by omega
        subst hq_eq
        rcases hql rfl with ⟨rfl, rfl⟩
        exact ⟨hlast.symm, T.property.2.1.symm⟩
      · rw [ite_eq_left (by omega)] at h; omega
    · exfalso; exact ne_of_block_gap hm (by omega) (by omega) (by omega)
        (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
    · exfalso; exact ne_of_block_gap hm (by omega) (by omega) (by omega)
        (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
    · exfalso; exact ne_of_block_gap hm (by omega) (by omega) (by omega)
        (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
  ⟨P.append T.val hlink hdisj hno_cross,
   by rw [IndPath.append_length, T.property.1],
   by rw [IndPath.append_head, hhead],
   by rw [IndPath.append_last, T.property.2.2.1]⟩

/-- The single finite exception: `(t, m, d) = (6, 8, 4)` (12 vertices). -/
private theorem exception_6_8_4 :
    ((Gm 8 (by omega)).addEdge (mkV 8 (by omega) 0 false false) (mkV 8 (by omega) 4 false false)).HasInducedCycle 12 := by
  let vs : List (Nat × Bool × Bool) :=
    [(0, false, false), (0, false, true), (1, true, false), (2, false, false),
     (3, false, true), (4, true, true), (5, true, false), (6, false, false),
     (7, false, true), (6, true, false), (5, false, true), (4, false, false)]
  let R := mkModPath (m := 8) (by omega) vs (by decide) (by decide) (by decide)
  exact R.val.to_addEdge_cycle (by rw [R.property.1]; rfl) (by omega) R.property.2.1 R.property.2.2

/-- `Δ = 4, d = 3` (`t = 4, m ≥ 6`): 8-vertex path. -/
private theorem caseA_4_d3 {m : Nat} (hm : m ≥ 6) :
    ((Gm m (by omega)).addEdge (mkV m (by omega) 0 false false) (mkV m (by omega) 3 false false)).HasInducedCycle 8 := by
  have hm3 : m ≥ 3 := by omega
  let vs : List (Nat × Bool × Bool) :=
    [(0, false, false), (0, false, true), (1, true, false), (2, false, true),
     (3, true, false), (2, true, true), (2, true, false), (3, false, false)]
  let R := mkSmallPath hm3 0 vs (by decide)
    (by intro v hv; simp [vs] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    (by decide)
  exact R.val.to_addEdge_cycle (by rw [R.property.1]; rfl) (by omega) R.property.2.1 R.property.2.2.1

/-- `Δ = 5` (`d = 2*t - 6 ≥ 4` even, `d + 2 < m`):
    `open001` + `runPos 2 (d-3)` + `[(d-1)^{01}, d^{11}, (d+1)^{10}, (d+2)^{00}, (d+1)^{00}, d^{00}]`. -/
private theorem caseA_5 {t m d : Nat} (ht : t ≥ 4) (hm_lo : t + 1 ≤ m)
    (hd_lo : 4 ≤ d) (hd_hi : d ≤ m / 2) (hdelta : 2 * t - 1 - d = 5) :
    ((Gm m (by omega)).addEdge (mkV m (by omega) 0 false false) (mkV m (by omega) d false false)).HasInducedCycle (2 * t) := by
  have hm3 : m ≥ 3 := by omega
  let P := open001_run hm3 (d - 3) (by omega) (by omega)
  let tvs : List (Nat × Bool × Bool) :=
    [(0, false, true), (1, true, true), (2, true, false), (3, false, false), (2, false, false), (1, false, false)]
  let T := mkSmallPath hm3 (d - 1) tvs (by decide)
    (by intro v hv; simp [tvs] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    (by decide)
  have hT_mem : ∀ v ∈ T.val.verts,
      v = mkV m hm3 (d - 1) false true ∨ v = mkV m hm3 d true true ∨
      v = mkV m hm3 (d + 1) true false ∨ v = mkV m hm3 (d + 2) false false ∨
      v = mkV m hm3 (d + 1) false false ∨ v = mkV m hm3 d false false := fun v hv => by
    rcases T.property.2.2.2 v hv with ⟨u, hu, rfl⟩
    simp [tvs] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by congr 1)
    · exact Or.inr (Or.inl (by congr 1; omega))
    · exact Or.inr (Or.inr (Or.inl (by congr 1; omega)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by congr 1; omega))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by congr 1; omega)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by congr 1; omega)))))
  have hlink : (Gm m hm3).adj P.val.last T.val.head := by
    rw [P.property.2.2.1, T.property.2.1]
    have h := adj_step_fwd hm3 (i := 1 + (d - 3)) (by omega) false false true
    rwa [show 1 + (d - 3) + 1 = d - 1 by omega] at h
  have hdisj : ∀ x ∈ P.val.verts, ∀ y ∈ T.val.verts, x ≠ y := by
    intro x hx y hy heq
    rcases P.property.2.2.2 x hx with rfl | rfl | rfl | ⟨q, hq1, hq2, rfl⟩ <;>
    rcases hT_mem y hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact mkV_ne_of_lt hm3 (by omega) (by omega) (Or.inl (by omega)) heq
  have hno_cross : ∀ x ∈ P.val.verts, ∀ y ∈ T.val.verts, (Gm m hm3).adj x y → x = P.val.last ∧ y = T.val.head := by
    intro x hx y hy hadj
    have hP_last : P.val.last = mkV m hm3 (1 + (d - 3)) false false := P.property.2.2.1
    have hT_head : T.val.head = mkV m hm3 (d - 1) false true := T.property.2.1
    rcases P.property.2.2.2 x hx with rfl | rfl | rfl | ⟨q, hq1, hq2, rfl⟩ <;>
    rcases hT_mem y hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (ne_of_block_gap hm3 (by omega) (by omega) (by omega) (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj).elim
    · exact (ne_of_block_gap hm3 (by omega) (by omega) (by omega) (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj).elim
    · exact (ne_of_block_gap hm3 (by omega) (by omega) (by omega) (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj).elim
    · exact (ne_of_block_gap hm3 (by omega) (by omega) (by omega) (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj).elim
    · exact (ne_of_block_gap hm3 (by omega) (by omega) (by omega) (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj).elim
    · exact (ne_of_block_gap hm3 (by omega) (by omega) (by omega) (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj).elim
    · exact (ne_of_block_gap hm3 (by omega) (by omega) (by omega) (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj).elim
    · exact (ne_of_block_gap hm3 (by omega) (by omega) (by omega) (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj).elim
    · exact (ne_of_block_gap hm3 (by omega) (by omega) (by omega) (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj).elim
    · exact (ne_of_block_gap hm3 (by omega) (by omega) (by omega) (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj).elim
    · exact (ne_of_block_gap hm3 (by omega) (by omega) (by omega) (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj).elim
    · exact (ne_of_block_gap hm3 (by omega) (by omega) (by omega) (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj).elim
    · exfalso; rcases adj_mkV_nat_symm hm3 (by omega) (by omega) _ _ _ _ hadj with ⟨e, _, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
      · omega
      · rw [ite_eq_left (by omega)] at e; omega
      · rw [ite_eq_left (by omega)] at e; omega
    · exact (ne_of_block_gap hm3 (by omega) (by omega) (by omega) (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj).elim
    · exact (ne_of_block_gap hm3 (by omega) (by omega) (by omega) (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj).elim
    · exact (ne_of_block_gap hm3 (by omega) (by omega) (by omega) (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj).elim
    · exact (ne_of_block_gap hm3 (by omega) (by omega) (by omega) (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj).elim
    · exact (ne_of_block_gap hm3 (by omega) (by omega) (by omega) (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj).elim
    · rcases adj_mkV_nat_symm hm3 (by omega) (by omega) _ _ _ _ hadj with ⟨e, _, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
      · omega
      · rw [ite_eq_left (by omega)] at e; exact ⟨by rw [hP_last]; congr 1; omega, hT_head.symm⟩
      · rw [ite_eq_left (by omega)] at e; omega
    · exfalso; rcases adj_mkV_nat_symm hm3 (by omega) (by omega) _ _ _ _ hadj with ⟨e, _, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
      · omega
      · rw [ite_eq_left (by omega)] at e; omega
      · rw [ite_eq_left (by omega)] at e; omega
    · exact (ne_of_block_gap hm3 (by omega) (by omega) (by omega) (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj).elim
    · exact (ne_of_block_gap hm3 (by omega) (by omega) (by omega) (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj).elim
    · exact (ne_of_block_gap hm3 (by omega) (by omega) (by omega) (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj).elim
    · exact (ne_of_block_gap hm3 (by omega) (by omega) (by omega) (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj).elim
  let Q := P.val.append T.val hlink hdisj hno_cross
  exact Q.to_addEdge_cycle
    (by rw [IndPath.append_length, P.property.1, T.property.1]; change d - 3 + 3 + 6 = 2 * t; omega)
    (by omega)
    (by rw [IndPath.append_head, P.property.2.1])
    (by rw [IndPath.append_last, T.property.2.2.1]; change mkV m hm3 (d - 1 + 1) false false = _; congr 1; omega)

/-! ### 7. Case C prefixes (`C.1, C.3, C.4, C.5, C.6`) + final `addSat_d` -/

/-- Helper to attach `[(d-1)^{01}, d^{11}, (d+1)^{10}]` (3 vertices) to any prefix ending at `(d-2)^{00}`
    inside `[0, d-2]` with `q = d - 2 → a = false ∧ b = false ∨ a = true ∧ b = true`. -/
private def attachBridge0 {m : Nat} (hm : m ≥ 3) (d : Nat) (hd : 5 ≤ d) (hdm : d + 2 < m)
    (P : IndPath m hm) (hhead : P.head = mkV m hm 0 false false)
    (hlast : P.last = mkV m hm (d - 2) false false)
    (hmem : ∀ v ∈ P.verts, ∃ q a b, q ≤ d - 2 ∧ v = mkV m hm q a b ∧
      (q = d - 2 → (a = false ∧ b = false) ∨ (a = true ∧ b = true))) :
    { Q : IndPath m hm //
      Q.verts.length = P.verts.length + 3 ∧
      Q.head = mkV m hm 0 false false ∧
      Q.last = mkV m hm (d + 1) true false ∧
      ∀ v ∈ Q.verts, v ∈ P.verts ∨
        v = mkV m hm (d - 1) false true ∨
        v = mkV m hm d true true ∨
        v = mkV m hm (d + 1) true false } :=
  let P1 := P.snoc (mkV m hm (d - 1) false true)
    (by rw [hlast]; have h := adj_step_fwd hm (i := d - 2) (by omega) false false true
        rwa [show d - 2 + 1 = d - 1 by omega] at h)
    (by intro hm'; rcases hmem _ hm' with ⟨q, a, b, hq, heq, _⟩
        exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)) heq)
    (by intro x hx hadj
        rcases hmem x hx with ⟨q, a, b, hq, rfl, hql⟩
        rcases adj_mkV_nat_symm hm (by omega) (by omega) _ _ _ _ hadj with ⟨h, _, _⟩ | ⟨h, h2⟩ | ⟨h, _⟩
        · omega
        · rw [ite_eq_left (by omega)] at h
          rcases hql (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hlast]; congr 1; omega
          · exact (Bool.false_ne_true h2.symm).elim
        · rw [ite_eq_left (by omega)] at h; omega)
  let P2 := P1.snoc (mkV m hm d true true)
    (by have hl : P1.last = mkV m hm (d - 1) false true := IndPath.append_last P (IndPath.single _) _ _ _
        rw [hl]; have h := adj_step_fwd hm (i := d - 1) (by omega) false true true
        rwa [show d - 1 + 1 = d by omega] at h)
    (by intro hm'
        simp only [P1, IndPath.snoc, IndPath.append, IndPath.single, List.mem_append, List.mem_singleton] at hm'
        rcases hm' with hxP | heq
        · rcases hmem _ hxP with ⟨q, a, b, hq, heq, _⟩
          exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)) heq
        · exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)) heq)
    (by intro x hx hadj
        have hl : P1.last = mkV m hm (d - 1) false true := IndPath.append_last P (IndPath.single _) _ _ _
        simp only [P1, IndPath.snoc, IndPath.append, IndPath.single, List.mem_append, List.mem_singleton] at hx
        rcases hx with hxP | rfl
        · exfalso; rcases hmem x hxP with ⟨q, a, b, hq, rfl, _⟩
          exact ne_of_block_gap hm (by omega) (by omega) (by omega)
            (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
        · exact hl.symm)
  let P3 := P2.snoc (mkV m hm (d + 1) true false)
    (by have hl : P2.last = mkV m hm d true true := IndPath.append_last P1 (IndPath.single _) _ _ _
        rw [hl]; exact adj_step_fwd hm (i := d) (by omega) true true false)
    (by intro hm'
        simp only [P2, P1, IndPath.snoc, IndPath.append, IndPath.single, List.mem_append, List.mem_singleton] at hm'
        rcases hm' with (hxP | heq) | heq
        · rcases hmem _ hxP with ⟨q, a, b, hq, heq, _⟩
          exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)) heq
        · exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)) heq
        · exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)) heq)
    (by intro x hx hadj
        have hl : P2.last = mkV m hm d true true := IndPath.append_last P1 (IndPath.single _) _ _ _
        simp only [P2, P1, IndPath.snoc, IndPath.append, IndPath.single, List.mem_append, List.mem_singleton] at hx
        rcases hx with (hxP | rfl) | rfl
        · exfalso; rcases hmem x hxP with ⟨q, a, b, hq, rfl, _⟩
          exact ne_of_block_gap hm (by omega) (by omega) (by omega)
            (by rw [ite_eq_left (by omega)]; omega)
            (by by_cases hw : d + 1 + 1 < m
                · rw [ite_eq_left hw]; omega
                · rw [ite_eq_right hw]; omega) _ _ _ _ hadj
        · exfalso; exact ne_of_block_gap hm (by omega) (by omega) (by omega)
            (by rw [ite_eq_left (by omega)]; omega)
            (by by_cases hw : d + 1 + 1 < m
                · rw [ite_eq_left hw]; omega
                · rw [ite_eq_right hw]; omega) _ _ _ _ hadj
        · exact hl.symm)
  ⟨P3,
   by simp only [P3, P2, P1, IndPath.snoc, IndPath.append_length, IndPath.single, List.length_singleton],
   by exact (IndPath.append_head P2 _ _ _ _).trans ((IndPath.append_head P1 _ _ _ _).trans ((IndPath.append_head P _ _ _ _).trans hhead)),
   by exact IndPath.append_last P2 (IndPath.single _) _ _ _,
   by intro v hv
      simp only [P3, P2, P1, IndPath.snoc, IndPath.append, IndPath.single, List.mem_append, List.mem_singleton] at hv
      rcases hv with ((hxP | rfl) | rfl) | rfl
      · exact Or.inl hxP
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))⟩

/-- Case C.1: `d = 2`, `t ≥ 5`, `m ≥ t + 1` (`s = t < m`). -/
private theorem caseC_1 {t m : Nat} (ht : t ≥ 5) (hm_lo : t + 1 ≤ m) :
    ((Gm m (by omega)).addEdge (mkV m (by omega) 0 false false) (mkV m (by omega) 2 false false)).HasInducedCycle (2 * t) := by
  have hm3 : m ≥ 3 := by omega
  let vs : List (Nat × Bool × Bool) :=
    [(0, false, false), (0, false, true), (1, true, true), (2, true, true), (3, true, false)]
  let R := mkSmallPath hm3 0 vs (by decide)
    (by intro v hv; simp [vs] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> omega)
    (by decide)
  let Q := attachSuffRLt hm3 2 t (by omega) (by omega) (by omega) R.val R.property.2.1 R.property.2.2.1
    (by intro v hv; rcases R.property.2.2.2 v hv with ⟨u, hu, rfl⟩
        simp [vs] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, false, false, by omega, rfl, fun _ => rfl, fun h => by omega, fun h => by omega, fun h => by omega⟩
        · exact ⟨0, false, true, by omega, rfl, fun _ => rfl, fun h => by omega, fun h => by omega, fun h => by omega⟩
        · exact ⟨1, true, true, by omega, rfl, fun h => by omega, fun _ => rfl, fun h => by omega, fun h => by omega⟩
        · exact ⟨2, true, true, by omega, rfl, fun h => by omega, fun h => by omega, fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩
        · exact ⟨3, true, false, by omega, rfl, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => ⟨rfl, rfl⟩⟩)
  exact Q.val.to_addEdge_cycle (by rw [Q.property.1, R.property.1]; change 5 + 2 * (t - 2) - 1 = 2 * t; omega) (by omega) Q.property.2.1 Q.property.2.2

/-- Case C.3: `d = 4`, `t ≥ 7`, `m ≥ t + 1` (`s = t < m`). -/
private theorem caseC_3 {t m : Nat} (ht : t ≥ 7) (hm_lo : t + 1 ≤ m) :
    ((Gm m (by omega)).addEdge (mkV m (by omega) 0 false false) (mkV m (by omega) 4 false false)).HasInducedCycle (2 * t) := by
  have hm3 : m ≥ 3 := by omega
  let vs : List (Nat × Bool × Bool) :=
    [(0, false, false), (1, false, true), (2, true, true), (1, true, true),
     (1, true, false), (2, false, false), (3, false, true), (4, true, true), (5, true, false)]
  let R := mkSmallPath hm3 0 vs (by decide)
    (by intro v hv; simp [vs] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    (by decide)
  let Q := attachSuffRLt hm3 4 t (by omega) (by omega) (by omega) R.val R.property.2.1 R.property.2.2.1
    (by intro v hv; rcases R.property.2.2.2 v hv with ⟨u, hu, rfl⟩
        simp [vs] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, false, false, by omega, rfl, fun _ => rfl, fun h => by omega, fun h => by omega, fun h => by omega⟩
        · exact ⟨1, false, true, by omega, rfl, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
        · exact ⟨2, true, true, by omega, rfl, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
        · exact ⟨1, true, true, by omega, rfl, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
        · exact ⟨1, true, false, by omega, rfl, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
        · exact ⟨2, false, false, by omega, rfl, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
        · exact ⟨3, false, true, by omega, rfl, fun h => by omega, fun _ => rfl, fun h => by omega, fun h => by omega⟩
        · exact ⟨4, true, true, by omega, rfl, fun h => by omega, fun h => by omega, fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩
        · exact ⟨5, true, false, by omega, rfl, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => ⟨rfl, rfl⟩⟩)
  exact Q.val.to_addEdge_cycle (by rw [Q.property.1, R.property.1]; change 9 + 2 * (t - 4) - 1 = 2 * t; omega) (by omega) Q.property.2.1 Q.property.2.2

/-- Case C.4: `d = 3*k (k ≥ 2)`, `t + 1 ≥ d + 3`, `m ≥ t + 1` (`s = t + 1 ≤ m`). -/
private theorem caseC_4 {t m d k : Nat} (ht : t ≥ 4) (hm_lo : t + 1 ≤ m)
    (hk : 2 ≤ k) (hd_eq : d = 3 * k) (hs : d + 3 ≤ t + 1) :
    ((Gm m (by omega)).addEdge (mkV m (by omega) 0 false false) (mkV m (by omega) d false false)).HasInducedCycle (2 * t) := by
  have hm3 : m ≥ 3 := by omega
  have hm4 : m ≥ 4 := by omega
  let B := makeBounceChain0 hm3 hm4 1 (k - 1) (by omega) (by omega)
  let B0 := B.path.cons (mkV m hm3 0 false false)
    (by rw [B.head_eq]; exact adj_step_fwd hm3 (i := 0) (by omega) false false false)
    (by intro hm'; rcases B.mem_bound _ hm' with ⟨q, a, b, hq1, hq2, heq, _, _⟩
        exact mkV_ne_of_lt hm3 (by omega) (by omega) (Or.inl (by omega)) heq)
    (by intro y hy hadj; rcases B.mem_bound y hy with ⟨q, a, b, hq1, hq2, rfl, hlo, _⟩
        rcases adj_mkV_nat_symm hm3 (by omega) (by omega) _ _ _ _ hadj with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · omega
        · rw [ite_eq_left (by omega)] at h; rcases hlo (by omega) with ⟨rfl, rfl⟩
          rw [B.head_eq]; congr 1; omega
        · by_cases hw : q + 1 < m
          · rw [ite_eq_left hw] at h; omega
          · rw [ite_eq_right hw] at h; omega)
  let B1 := B0.snoc (mkV m hm3 (d - 2) false false)
    (by have hl : B0.last = mkV m hm3 (1 + 3 * (k - 1) - 1) false false :=
          (IndPath.append_last (IndPath.single _) B.path _ _ _).trans B.last_eq
        rw [hl]; have h := adj_step_fwd hm3 (i := 1 + 3 * (k - 1) - 1) (by omega) false false false
        rwa [show 1 + 3 * (k - 1) - 1 + 1 = d - 2 by omega] at h)
    (by intro hm'
        simp only [B0, IndPath.cons, IndPath.append, IndPath.single, List.mem_append, List.mem_singleton] at hm'
        rcases hm' with heq | hxB
        · exact mkV_ne_of_lt hm3 (by omega) (by omega) (Or.inl (by omega)) heq
        · rcases B.mem_bound _ hxB with ⟨q, a, b, hq1, hq2, heq, _, _⟩
          exact mkV_ne_of_lt hm3 (by omega) (by omega) (Or.inl (by omega)) heq)
    (by intro x hx hadj
        have hl : B0.last = mkV m hm3 (1 + 3 * (k - 1) - 1) false false :=
          (IndPath.append_last (IndPath.single _) B.path _ _ _).trans B.last_eq
        simp only [B0, IndPath.cons, IndPath.append, IndPath.single, List.mem_append, List.mem_singleton] at hx
        rcases hx with rfl | hxB
        · exfalso; exact ne_of_block_gap hm3 (by omega) (by omega) (by omega)
            (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
        · rcases B.mem_bound x hxB with ⟨q, a, b, hq1, hq2, rfl, _, hhi⟩
          rcases adj_mkV_nat_symm hm3 (by omega) (by omega) _ _ _ _ hadj with ⟨h, _, _⟩ | ⟨h, h2⟩ | ⟨h, _⟩
          · omega
          · rw [ite_eq_left (by omega)] at h
            rcases hhi (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [hl]; congr 1; omega
            · exact (Bool.false_ne_true h2.symm).elim
          · rw [ite_eq_left (by omega)] at h; omega)
  have hB1_mem : ∀ v ∈ B1.verts, ∃ q a b, q ≤ d - 2 ∧ v = mkV m hm3 q a b ∧
      (q = 0 → a = false ∧ b = false) ∧ (q = 1 → a = false) ∧
      (q = d - 2 → (a = false ∧ b = false) ∨ (a = true ∧ b = true)) := by
    intro v hv
    simp only [B1, B0, IndPath.snoc, IndPath.cons, IndPath.append, IndPath.single, List.mem_append, List.mem_singleton] at hv
    rcases hv with (rfl | hxB) | rfl
    · exact ⟨0, false, false, by omega, rfl, fun _ => ⟨rfl, rfl⟩, fun h => by omega, fun h => by omega⟩
    · rcases B.mem_bound v hxB with ⟨q, a, b, hq1, hq2, rfl, hlo, _⟩
      exact ⟨q, a, b, by omega, rfl, fun h => by omega, fun h => (hlo (by omega)).1, fun h => by omega⟩
    · exact ⟨d - 2, false, false, by omega, rfl, fun h => by omega, fun h => by omega, fun _ => Or.inl ⟨rfl, rfl⟩⟩
  let P := attachBridge0 hm3 d (by omega) (by omega) B1
    (by exact (IndPath.append_head B0 _ _ _ _).trans (IndPath.append_head (IndPath.single _) B.path _ _ _))
    (by exact IndPath.append_last B0 (IndPath.single _) _ _ _)
    (fun v hv => by rcases hB1_mem v hv with ⟨q, a, b, hq, rfl, _, _, hql⟩; exact ⟨q, a, b, hq, rfl, hql⟩)
  have hB0_len : B0.verts.length = 1 + B.path.verts.length :=
    IndPath.append_length (IndPath.single (mkV m hm3 0 false false)) B.path _ _ _
  have hB1_len : B1.verts.length = B0.verts.length + 1 :=
    IndPath.append_length B0 (IndPath.single (mkV m hm3 (d - 2) false false)) _ _ _
  by_cases heq_m : t + 1 = m
  · let Q := attachSuffREqM hm3 d (by omega) (by omega) P.val P.property.2.1 P.property.2.2.1
      (fun v hv => by
        rcases P.property.2.2.2 v hv with hvB | rfl | rfl | rfl
        · rcases hB1_mem v hvB with ⟨q, a, b, hq, rfl, h0, h1, _⟩
          exact ⟨q, a, b, by omega, rfl, h0, h1, fun h => by omega, fun h => by omega, fun h => by omega⟩
        · exact ⟨d - 1, false, true, by omega, rfl, fun h => by omega, fun h => by omega, fun _ => rfl, fun h => by omega, fun h => by omega⟩
        · exact ⟨d, true, true, by omega, rfl, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩
        · exact ⟨d + 1, true, false, by omega, rfl, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => ⟨rfl, rfl⟩⟩)
    exact Q.val.to_addEdge_cycle
      (by rw [Q.property.1, P.property.1, hB1_len, hB0_len, B.len_eq]; omega)
      (by omega) Q.property.2.1 Q.property.2.2
  · let Q := attachSuffRLt hm3 d (t + 1) (by omega) hs (by omega) P.val P.property.2.1 P.property.2.2.1
      (fun v hv => by
        rcases P.property.2.2.2 v hv with hvB | rfl | rfl | rfl
        · rcases hB1_mem v hvB with ⟨q, a, b, hq, rfl, h0, _, _⟩
          exact ⟨q, a, b, by omega, rfl, fun h => (h0 h).1, fun h => by omega, fun h => by omega, fun h => by omega⟩
        · exact ⟨d - 1, false, true, by omega, rfl, fun h => by omega, fun _ => rfl, fun h => by omega, fun h => by omega⟩
        · exact ⟨d, true, true, by omega, rfl, fun h => by omega, fun h => by omega, fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩
        · exact ⟨d + 1, true, false, by omega, rfl, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => ⟨rfl, rfl⟩⟩)
    exact Q.val.to_addEdge_cycle
      (by rw [Q.property.1, P.property.1, hB1_len, hB0_len, B.len_eq]; omega)
      (by omega) Q.property.2.1 Q.property.2.2

/-- Case C.5: `d = 3*k + 1 (k ≥ 2)`, `t ≥ d + 3`, `m ≥ t + 1` (`s = t < m`). -/
private theorem caseC_5 {t m d k : Nat} (ht : t ≥ 4) (hm_lo : t + 1 ≤ m)
    (hk : 2 ≤ k) (hd_eq : d = 3 * k + 1) (hs : d + 3 ≤ t) :
    ((Gm m (by omega)).addEdge (mkV m (by omega) 0 false false) (mkV m (by omega) d false false)).HasInducedCycle (2 * t) := by
  have hm3 : m ≥ 3 := by omega
  have hm4 : m ≥ 4 := by omega
  let B := makeBounceChain0 hm3 hm4 0 k (by omega) (by omega)
  let P := attachBridge0 hm3 d (by omega) (by omega) B.path B.head_eq
    (by rw [B.last_eq]; congr 1; omega)
    (by intro v hv; rcases B.mem_bound v hv with ⟨q, a, b, hq1, hq2, rfl, _, hhi⟩
        exact ⟨q, a, b, by omega, rfl, fun h => hhi (by omega)⟩)
  let Q := attachSuffRLt hm3 d t (by omega) hs (by omega) P.val P.property.2.1 P.property.2.2.1
    (fun v hv => by
      rcases P.property.2.2.2 v hv with hvB | rfl | rfl | rfl
      · rcases B.mem_bound v hvB with ⟨q, a, b, hq1, hq2, rfl, hlo, _⟩
        exact ⟨q, a, b, by omega, rfl, fun h => (hlo h).1, fun h => by omega, fun h => by omega, fun h => by omega⟩
      · exact ⟨d - 1, false, true, by omega, rfl, fun h => by omega, fun _ => rfl, fun h => by omega, fun h => by omega⟩
      · exact ⟨d, true, true, by omega, rfl, fun h => by omega, fun h => by omega, fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩
      · exact ⟨d + 1, true, false, by omega, rfl, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => ⟨rfl, rfl⟩⟩)
  exact Q.val.to_addEdge_cycle
    (by rw [Q.property.1, P.property.1, B.len_eq]; omega)
    (by omega) Q.property.2.1 Q.property.2.2

/-- Case C.6: `d = 3*k + 2 (k ≥ 1)`, `t ≥ d + 3`, `m ≥ t + 1` (`s = t < m`). -/
private theorem caseC_6 {t m d k : Nat} (ht : t ≥ 4) (hm_lo : t + 1 ≤ m)
    (hk : 1 ≤ k) (hd_eq : d = 3 * k + 2) (hs : d + 3 ≤ t) :
    ((Gm m (by omega)).addEdge (mkV m (by omega) 0 false false) (mkV m (by omega) d false false)).HasInducedCycle (2 * t) := by
  have hm3 : m ≥ 3 := by omega
  have hm4 : m ≥ 4 := by omega
  let ovs : List (Nat × Bool × Bool) :=
    [(0, false, false), (0, false, true), (1, true, false), (2, false, false),
     (3, false, false), (2, true, false), (2, true, true), (3, true, true)]
  let O := mkSmallPath hm3 0 ovs (by decide)
    (by intro v hv; simp [ovs] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    (by decide)
  have hO_mem : ∀ v ∈ O.val.verts, ∃ q a b, q ≤ 3 ∧ v = mkV m hm3 q a b ∧
      (q = 0 → a = false) ∧ (q = 3 → (a = false ∧ b = false) ∨ (a = true ∧ b = true)) := by
    intro v hv; rcases O.property.2.2.2 v hv with ⟨u, hu, rfl⟩
    simp [ovs] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, false, false, by omega, rfl, fun _ => rfl, fun h => by omega⟩
    · exact ⟨0, false, true, by omega, rfl, fun _ => rfl, fun h => by omega⟩
    · exact ⟨1, true, false, by omega, rfl, fun h => by omega, fun h => by omega⟩
    · exact ⟨2, false, false, by omega, rfl, fun h => by omega, fun h => by omega⟩
    · exact ⟨3, false, false, by omega, rfl, fun h => by omega, fun _ => Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨2, true, false, by omega, rfl, fun h => by omega, fun h => by omega⟩
    · exact ⟨2, true, true, by omega, rfl, fun h => by omega, fun h => by omega⟩
    · exact ⟨3, true, true, by omega, rfl, fun h => by omega, fun _ => Or.inr ⟨rfl, rfl⟩⟩
  by_cases hk1 : k = 1
  · -- `d = 5`: append `[4^{11}, 5^{11}, 6^{10}]` directly to `O`
    have hd5 : d = 5 := by omega
    subst hd5
    have hO_last : O.val.last = mkV m hm3 3 true true := O.property.2.2.1
    let B1 := O.val.snoc (mkV m hm3 4 true true)
      (by rw [hO_last]; exact adj_step_fwd hm3 (i := 3) (by omega) true true true)
      (by intro hm'; rcases hO_mem _ hm' with ⟨q, a, b, hq, heq, _, _⟩
          exact mkV_ne_of_lt hm3 (by omega) (by omega) (Or.inl (by omega)) heq)
      (by intro x hx hadj; rcases hO_mem x hx with ⟨q, a, b, hq, rfl, _, hq3⟩
          rcases adj_mkV_nat_symm hm3 (by omega) (by omega) _ _ _ _ hadj with ⟨h, _, _⟩ | ⟨h, h2⟩ | ⟨h, _⟩
          · omega
          · rw [ite_eq_left (by omega)] at h
            have hq_eq : q = 3 := by omega
            subst hq_eq
            rcases hq3 rfl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (Bool.false_ne_true h2).elim
            · exact hO_last.symm
          · rw [ite_eq_left (by omega)] at h; omega)
    let B2 := B1.snoc (mkV m hm3 5 true true)
      (by have hl : B1.last = mkV m hm3 4 true true := IndPath.append_last O.val (IndPath.single _) _ _ _
          rw [hl]; exact adj_step_fwd hm3 (i := 4) (by omega) true true true)
      (by intro hm'
          simp only [B1, IndPath.snoc, IndPath.append, IndPath.single, List.mem_append, List.mem_singleton] at hm'
          rcases hm' with hxO | heq
          · rcases hO_mem _ hxO with ⟨q, a, b, hq, heq, _, _⟩
            exact mkV_ne_of_lt hm3 (by omega) (by omega) (Or.inl (by omega)) heq
          · exact mkV_ne_of_lt hm3 (by omega) (by omega) (Or.inl (by omega)) heq)
      (by intro x hx hadj
          have hl : B1.last = mkV m hm3 4 true true := IndPath.append_last O.val (IndPath.single _) _ _ _
          simp only [B1, IndPath.snoc, IndPath.append, IndPath.single, List.mem_append, List.mem_singleton] at hx
          rcases hx with hxO | rfl
          · exfalso; rcases hO_mem x hxO with ⟨q, a, b, hq, rfl, _, _⟩
            exact ne_of_block_gap hm3 (by omega) (by omega) (by omega)
              (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
          · exact hl.symm)
    let B3 := B2.snoc (mkV m hm3 6 true false)
      (by have hl : B2.last = mkV m hm3 5 true true := IndPath.append_last B1 (IndPath.single _) _ _ _
          rw [hl]; exact adj_step_fwd hm3 (i := 5) (by omega) true true false)
      (by intro hm'
          simp only [B2, B1, IndPath.snoc, IndPath.append, IndPath.single, List.mem_append, List.mem_singleton] at hm'
          rcases hm' with (hxO | heq) | heq
          · rcases hO_mem _ hxO with ⟨q, a, b, hq, heq, _, _⟩
            exact mkV_ne_of_lt hm3 (by omega) (by omega) (Or.inl (by omega)) heq
          · exact mkV_ne_of_lt hm3 (by omega) (by omega) (Or.inl (by omega)) heq
          · exact mkV_ne_of_lt hm3 (by omega) (by omega) (Or.inl (by omega)) heq)
      (by intro x hx hadj
          have hl : B2.last = mkV m hm3 5 true true := IndPath.append_last B1 (IndPath.single _) _ _ _
          simp only [B2, B1, IndPath.snoc, IndPath.append, IndPath.single, List.mem_append, List.mem_singleton] at hx
          rcases hx with (hxO | rfl) | rfl
          · exfalso; rcases hO_mem x hxO with ⟨q, a, b, hq, rfl, _, _⟩
            exact ne_of_block_gap hm3 (by omega) (by omega) (by omega)
              (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
          · exfalso; exact ne_of_block_gap hm3 (by omega) (by omega) (by omega)
              (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
          · exact hl.symm)
    let Q := attachSuffRLt hm3 5 t (by omega) hs (by omega) B3
      (by exact (IndPath.append_head B2 _ _ _ _).trans ((IndPath.append_head B1 _ _ _ _).trans ((IndPath.append_head O.val _ _ _ _).trans O.property.2.1)))
      (by exact IndPath.append_last B2 (IndPath.single _) _ _ _)
      (by intro v hv
          simp only [B3, B2, B1, IndPath.snoc, IndPath.append, IndPath.single, List.mem_append, List.mem_singleton] at hv
          rcases hv with ((hxO | rfl) | rfl) | rfl
          · rcases hO_mem v hxO with ⟨q, a, b, hq, rfl, h0, _⟩
            exact ⟨q, a, b, by omega, rfl, h0, fun h => by omega, fun h => by omega, fun h => by omega⟩
          · exact ⟨4, true, true, by omega, rfl, fun h => by omega, fun _ => rfl, fun h => by omega, fun h => by omega⟩
          · exact ⟨5, true, true, by omega, rfl, fun h => by omega, fun h => by omega, fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩
          · exact ⟨6, true, false, by omega, rfl, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => ⟨rfl, rfl⟩⟩)
    have hB1_len : B1.verts.length = O.val.verts.length + 1 :=
      IndPath.append_length O.val (IndPath.single _) _ _ _
    have hB2_len : B2.verts.length = B1.verts.length + 1 :=
      IndPath.append_length B1 (IndPath.single _) _ _ _
    have hB3_len : B3.verts.length = B2.verts.length + 1 :=
      IndPath.append_length B2 (IndPath.single _) _ _ _
    exact Q.val.to_addEdge_cycle
      (by rw [Q.property.1, hB3_len, hB2_len, hB1_len, O.property.1]; change 8 + 1 + 1 + 1 + 2 * (t - 5) - 1 = 2 * t; omega)
      (by omega) Q.property.2.1 Q.property.2.2
  · -- `k ≥ 2`: append `makeBounceChain1 4 (k-1)` + `[(d-1)^{11}, d^{11}, (d+1)^{10}]`
    let B := makeBounceChain1 hm3 hm4 4 (k - 1) (by omega) (by omega)
    let M := O.val.append B.val
      (by rw [O.property.2.2.1, B.property.2.1]; exact adj_step_fwd hm3 (i := 3) (by omega) true true true)
      (by intro x hx y hy heq
          rcases hO_mem x hx with ⟨q, a, b, hq, rfl, _, _⟩
          rcases B.property.2.2.2 y hy with ⟨r, c, e, hr1, hr2, rfl, _, _⟩
          exact mkV_ne_of_lt hm3 (by omega) (by omega) (Or.inl (by omega)) heq)
      (by intro x hx y hy hadj
          rcases hO_mem x hx with ⟨q, a, b, hq, rfl, _, hq3⟩
          rcases B.property.2.2.2 y hy with ⟨r, c, e, hr1, hr2, rfl, hlo, _⟩
          rcases adj_mkV_nat_symm hm3 (by omega) (by omega) _ _ _ _ hadj with ⟨h, _, _⟩ | ⟨h, h2⟩ | ⟨h, _⟩
          · omega
          · rw [ite_eq_left (by omega)] at h
            have hq_eq : q = 3 := by omega
            subst hq_eq
            have hr_eq : r = 4 := by omega
            subst hr_eq
            have hO_last' : O.val.last = mkV m hm3 3 true true := O.property.2.2.1
            rcases hq3 rfl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hlo rfl with ⟨rfl, rfl⟩; exact (Bool.false_ne_true h2).elim
            · rcases hlo rfl with ⟨rfl, rfl⟩
              exact ⟨hO_last'.symm, B.property.2.1.symm⟩
          · rw [ite_eq_left (by omega)] at h; omega)
    let M1 := M.snoc (mkV m hm3 (d - 1) true true)
      (by have hl : M.last = mkV m hm3 (4 + 3 * (k - 1) - 1) true true :=
            (IndPath.append_last O.val B.val _ _ _).trans B.property.2.2.1
          rw [hl]; have h := adj_step_fwd hm3 (i := 4 + 3 * (k - 1) - 1) (by omega) true true true
          rwa [show 4 + 3 * (k - 1) - 1 + 1 = d - 1 by omega] at h)
      (by intro hm'
          rcases (IndPath.mem_append_iff _ _ _ _ _ _).mp hm' with hxO | hxB
          · rcases hO_mem _ hxO with ⟨q, a, b, hq, heq, _, _⟩
            exact mkV_ne_of_lt hm3 (by omega) (by omega) (Or.inl (by omega)) heq
          · rcases B.property.2.2.2 _ hxB with ⟨r, c, e, hr1, hr2, heq, _, _⟩
            exact mkV_ne_of_lt hm3 (by omega) (by omega) (Or.inl (by omega)) heq)
      (by intro x hx hadj
          have hl : M.last = mkV m hm3 (4 + 3 * (k - 1) - 1) true true :=
            (IndPath.append_last O.val B.val _ _ _).trans B.property.2.2.1
          rcases (IndPath.mem_append_iff _ _ _ _ _ x).mp hx with hxO | hxB
          · exfalso; rcases hO_mem x hxO with ⟨q, a, b, hq, rfl, _, _⟩
            exact ne_of_block_gap hm3 (by omega) (by omega) (by omega)
              (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
          · rcases B.property.2.2.2 x hxB with ⟨r, c, e, hr1, hr2, rfl, _, hhi⟩
            rcases adj_mkV_nat_symm hm3 (by omega) (by omega) _ _ _ _ hadj with ⟨h, _, _⟩ | ⟨h, h2⟩ | ⟨h, _⟩
            · omega
            · rw [ite_eq_left (by omega)] at h
              rcases hhi (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rw [hl]; congr 1; omega
              · exact (Bool.false_ne_true h2).elim
            · rw [ite_eq_left (by omega)] at h; omega)
    let M2 := M1.snoc (mkV m hm3 d true true)
      (by have hl : M1.last = mkV m hm3 (d - 1) true true := IndPath.append_last M (IndPath.single _) _ _ _
          rw [hl]; have h := adj_step_fwd hm3 (i := d - 1) (by omega) true true true
          rwa [show d - 1 + 1 = d by omega] at h)
      (by intro hm'
          simp only [M1, IndPath.snoc, IndPath.append, IndPath.single, List.mem_append, List.mem_singleton] at hm'
          rcases hm' with hxM | heq
          · rcases (IndPath.mem_append_iff _ _ _ _ _ _).mp hxM with hxO | hxB
            · rcases hO_mem _ hxO with ⟨q, a, b, hq, heq, _, _⟩
              exact mkV_ne_of_lt hm3 (by omega) (by omega) (Or.inl (by omega)) heq
            · rcases B.property.2.2.2 _ hxB with ⟨r, c, e, hr1, hr2, heq, _, _⟩
              exact mkV_ne_of_lt hm3 (by omega) (by omega) (Or.inl (by omega)) heq
          · exact mkV_ne_of_lt hm3 (by omega) (by omega) (Or.inl (by omega)) heq)
      (by intro x hx hadj
          have hl : M1.last = mkV m hm3 (d - 1) true true := IndPath.append_last M (IndPath.single _) _ _ _
          simp only [M1, IndPath.snoc, IndPath.append, IndPath.single, List.mem_append, List.mem_singleton] at hx
          rcases hx with hxM | rfl
          · exfalso; rcases (IndPath.mem_append_iff _ _ _ _ _ x).mp hxM with hxO | hxB
            · rcases hO_mem x hxO with ⟨q, a, b, hq, rfl, _, _⟩
              exact ne_of_block_gap hm3 (by omega) (by omega) (by omega)
                (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
            · rcases B.property.2.2.2 x hxB with ⟨r, c, e, hr1, hr2, rfl, _, _⟩
              exact ne_of_block_gap hm3 (by omega) (by omega) (by omega)
                (by rw [ite_eq_left (by omega)]; omega) (by rw [ite_eq_left (by omega)]; omega) _ _ _ _ hadj
          · exact hl.symm)
    let M3 := M2.snoc (mkV m hm3 (d + 1) true false)
      (by have hl : M2.last = mkV m hm3 d true true := IndPath.append_last M1 (IndPath.single _) _ _ _
          rw [hl]; exact adj_step_fwd hm3 (i := d) (by omega) true true false)
      (by intro hm'
          simp only [M2, M1, IndPath.snoc, IndPath.append, IndPath.single, List.mem_append, List.mem_singleton] at hm'
          rcases hm' with (hxM | heq) | heq
          · rcases (IndPath.mem_append_iff _ _ _ _ _ _).mp hxM with hxO | hxB
            · rcases hO_mem _ hxO with ⟨q, a, b, hq, heq, _, _⟩
              exact mkV_ne_of_lt hm3 (by omega) (by omega) (Or.inl (by omega)) heq
            · rcases B.property.2.2.2 _ hxB with ⟨r, c, e, hr1, hr2, heq, _, _⟩
              exact mkV_ne_of_lt hm3 (by omega) (by omega) (Or.inl (by omega)) heq
          · exact mkV_ne_of_lt hm3 (by omega) (by omega) (Or.inl (by omega)) heq
          · exact mkV_ne_of_lt hm3 (by omega) (by omega) (Or.inl (by omega)) heq)
      (by intro x hx hadj
          have hl : M2.last = mkV m hm3 d true true := IndPath.append_last M1 (IndPath.single _) _ _ _
          simp only [M2, M1, IndPath.snoc, IndPath.append, IndPath.single, List.mem_append, List.mem_singleton] at hx
          rcases hx with (hxM | rfl) | rfl
          · exfalso; rcases (IndPath.mem_append_iff _ _ _ _ _ x).mp hxM with hxO | hxB
            · rcases hO_mem x hxO with ⟨q, a, b, hq, rfl, _, _⟩
              exact ne_of_block_gap hm3 (by omega) (by omega) (by omega)
                (by rw [ite_eq_left (by omega)]; omega)
                (by by_cases hw : d + 1 + 1 < m
                    · rw [ite_eq_left hw]; omega
                    · rw [ite_eq_right hw]; omega) _ _ _ _ hadj
            · rcases B.property.2.2.2 x hxB with ⟨r, c, e, hr1, hr2, rfl, _, _⟩
              exact ne_of_block_gap hm3 (by omega) (by omega) (by omega)
                (by rw [ite_eq_left (by omega)]; omega)
                (by by_cases hw : d + 1 + 1 < m
                    · rw [ite_eq_left hw]; omega
                    · rw [ite_eq_right hw]; omega) _ _ _ _ hadj
          · exfalso; exact ne_of_block_gap hm3 (by omega) (by omega) (by omega)
              (by rw [ite_eq_left (by omega)]; omega)
              (by by_cases hw : d + 1 + 1 < m
                  · rw [ite_eq_left hw]; omega
                  · rw [ite_eq_right hw]; omega) _ _ _ _ hadj
          · exact hl.symm)
    let Q := attachSuffRLt hm3 d t (by omega) hs (by omega) M3
      (by exact (IndPath.append_head M2 _ _ _ _).trans ((IndPath.append_head M1 _ _ _ _).trans ((IndPath.append_head M _ _ _ _).trans ((IndPath.append_head O.val B.val _ _ _).trans O.property.2.1))))
      (by exact IndPath.append_last M2 (IndPath.single _) _ _ _)
      (by intro v hv
          simp only [M3, M2, M1, IndPath.snoc, IndPath.append, IndPath.single, List.mem_append, List.mem_singleton] at hv
          rcases hv with ((hxM | rfl) | rfl) | rfl
          · rcases (IndPath.mem_append_iff _ _ _ _ _ v).mp hxM with hxO | hxB
            · rcases hO_mem v hxO with ⟨q, a, b, hq, rfl, h0, _⟩
              exact ⟨q, a, b, by omega, rfl, h0, fun h => by omega, fun h => by omega, fun h => by omega⟩
            · rcases B.property.2.2.2 v hxB with ⟨r, c, e, hr1, hr2, rfl, _, _⟩
              exact ⟨r, c, e, by omega, rfl, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
          · exact ⟨d - 1, true, true, by omega, rfl, fun h => by omega, fun _ => rfl, fun h => by omega, fun h => by omega⟩
          · exact ⟨d, true, true, by omega, rfl, fun h => by omega, fun h => by omega, fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩
          · exact ⟨d + 1, true, false, by omega, rfl, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => ⟨rfl, rfl⟩⟩)
    have hM_len : M.verts.length = O.val.verts.length + B.val.verts.length :=
      IndPath.append_length O.val B.val _ _ _
    have hM1_len : M1.verts.length = M.verts.length + 1 :=
      IndPath.append_length M (IndPath.single _) _ _ _
    have hM2_len : M2.verts.length = M1.verts.length + 1 :=
      IndPath.append_length M1 (IndPath.single _) _ _ _
    have hM3_len : M3.verts.length = M2.verts.length + 1 :=
      IndPath.append_length M2 (IndPath.single _) _ _ _
    have hO_len : O.val.verts.length = 8 := O.property.1
    exact Q.val.to_addEdge_cycle
      (by rw [Q.property.1, hM3_len, hM2_len, hM1_len, hM_len, hO_len, B.property.1]; omega)
      (by omega) Q.property.2.1 Q.property.2.2

/-- **Main non-edge orbit theorem (`σ_d`):**
    For all `t ≥ 4`, `t + 1 ≤ m ≤ 4*t - 1`, `¬(m ≤ 2*t ∧ m % 3 = (2*t) % 3)`,
    and `2 ≤ d ≤ m / 2`, `Gm m + (0^{00}, d^{00})` contains an induced `C_{2t}`. -/
theorem addSat_d {t m d : Nat} (ht : t ≥ 4) (hm_lo : t + 1 ≤ m) (hm_hi : m ≤ 4 * t - 1)
    (hforb : ¬(m ≤ 2 * t ∧ m % 3 = (2 * t) % 3)) (hd_lo : 2 ≤ d) (hd_hi : d ≤ m / 2) :
    ((Gm m (by omega)).addEdge (mkV m (by omega) 0 false false) (mkV m (by omega) d false false)).HasInducedCycle (2 * t) := by
  have hm3 : m ≥ 3 := by omega
  have hd_le : d ≤ 2 * t - 1 := by omega
  by_cases hexc : t = 6 ∧ m = 8 ∧ d = 4
  · rcases hexc with ⟨rfl, rfl, rfl⟩; exact exception_6_8_4
  · by_cases h0 : 2 * t - 1 - d = 0
    · -- Case A, Δ = 0
      let R := runPos hm3 0 (d + 1) false (by omega) ⟨by omega, by omega⟩
      exact R.to_addEdge_cycle (by rw [runPos_length]; omega) (by omega)
        (runPos_head hm3 _ _ _ _ _) (by rw [runPos_last]; congr 1; omega)
    · by_cases h1 : 2 * t - 1 - d = 1
      · -- Case A, Δ = 1
        let P := open001_run hm3 (d - 1) (by omega) (by omega)
        exact P.val.to_addEdge_cycle (by rw [P.property.1]; omega) (by omega)
          P.property.2.1 (by rw [P.property.2.2.1]; congr 1; omega)
      · by_cases h2 : 2 * t - 1 - d = 2
        · -- Case A, Δ = 2
          let R := runPos hm3 0 (d - 1) false (by omega) ⟨by omega, by omega⟩
          let Q := attachTailPlus2 hm3 (by omega) d (by omega) (by omega) R
            (runPos_head hm3 _ _ _ _ _) (by rw [runPos_last]; congr 1; omega)
            (fun v hv => by rcases (mem_runPos_iff hm3 _ _ _ _ _ v).mp hv with ⟨q, hq1, hq2, rfl⟩
                            exact ⟨q, false, false, by omega, rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩)
          exact Q.val.to_addEdge_cycle (by rw [Q.property.1, runPos_length]; omega) (by omega)
            Q.property.2.1 Q.property.2.2
        · by_cases h3 : 2 * t - 1 - d = 3
          · -- Case A, Δ = 3
            let P := open001_run hm3 (d - 3) (by omega) (by omega)
            let Q := attachTailPlus2 hm3 (by omega) d (by omega) (by omega) P.val
              P.property.2.1 (by rw [P.property.2.2.1]; congr 1; omega)
              (fun v hv => by rcases P.property.2.2.2 v hv with rfl | rfl | rfl | ⟨q, hq1, hq2, rfl⟩
                              · exact ⟨0, false, false, by omega, rfl, fun h => by omega, fun _ => rfl⟩
                              · exact ⟨0, false, true, by omega, rfl, fun h => by omega, fun _ => rfl⟩
                              · exact ⟨1, true, false, by omega, rfl, fun h => by omega, fun h => by omega⟩
                              · exact ⟨q, false, false, by omega, rfl, fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩)
            exact Q.val.to_addEdge_cycle (by rw [Q.property.1, P.property.1]; omega) (by omega)
              Q.property.2.1 Q.property.2.2
          · by_cases h4 : 2 * t - 1 - d = 4
            · -- Case A, Δ = 4 (`d = 3` or `d ≥ 5` odd)
              by_cases hd3 : d = 3
              · have ht4 : t = 4 := by omega
                subst ht4; subst hd3; exact caseA_4_d3 (m := m) (by omega)
              · let P := open9_run hm3 (by omega) (d - 4) (by omega) (by omega)
                exact P.val.to_addEdge_cycle (by rw [P.property.1]; omega) (by omega)
                  P.property.2.1 (by rw [P.property.2.2.1]; congr 1; omega)
            · by_cases h5 : 2 * t - 1 - d = 5 ∧ d ≥ 3
              · -- Case A, Δ = 5 (`d ≥ 4` even)
                exact caseA_5 ht hm_lo (by omega) hd_hi h5.1
              · by_cases h6 : 2 * t - 1 - d = 6 ∧ d ≥ 6
                · -- Case A, Δ = 6 (`d ≥ 7` odd)
                  let P := open9_run hm3 (by omega) (d - 6) (by omega) (by omega)
                  let Q := attachTailPlus2 hm3 (by omega) d (by omega) (by omega) P.val
                    P.property.2.1 (by rw [P.property.2.2.1]; congr 1; omega)
                    (fun v hv => by rcases P.property.2.2.2 v hv with ⟨q, a, b, hq, rfl, _, hq0⟩ | ⟨q, hq1, hq2, rfl⟩
                                    · exact ⟨q, a, b, by omega, rfl, fun h => by omega, hq0⟩
                                    · exact ⟨q, false, false, by omega, rfl, fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩)
                  exact Q.val.to_addEdge_cycle (by rw [Q.property.1, P.property.1]; omega) (by omega)
                    Q.property.2.1 Q.property.2.2
                · -- Remaining cases: `Δ ≥ 5` (Case B or Case C).
                  by_cases hdev : d % 2 = 0
                  · by_cases hmB : m ≥ t + d / 2 + 1
                    · exact caseB_even ht hm_lo hd_lo hdev (by omega) hmB
                    · -- Case C for even `d` (`d = 2, 4`, `3k`, `3k+1`, `3k+2`)
                      by_cases hd2 : d = 2
                      · subst hd2; exact caseC_1 (by omega) hm_lo
                      · by_cases hd4 : d = 4
                        · subst hd4; exact caseC_3 (by omega) hm_lo
                        · match hmod : d % 3 with
                          | 0 => exact caseC_4 ht hm_lo (k := d / 3) (by omega) (by omega) (by omega)
                          | 1 => exact caseC_5 ht hm_lo (k := d / 3) (by omega) (by omega) (by omega)
                          | 2 => exact caseC_6 ht hm_lo (k := d / 3) (by omega) (by omega) (by omega)
                          | n + 3 => omega
                  · by_cases hmB : m ≥ t + d / 2
                    · exact caseB_odd ht hm_lo (by omega) (by omega) (by omega) hmB
                    · -- Case C for odd `d` (`d ≥ 5`, `3k`, `3k+1`, `3k+2`)
                      match hmod : d % 3 with
                      | 0 => exact caseC_4 ht hm_lo (k := d / 3) (by omega) (by omega) (by omega)
                      | 1 => exact caseC_5 ht hm_lo (k := d / 3) (by omega) (by omega) (by omega)
                      | 2 => exact caseC_6 ht hm_lo (k := d / 3) (by omega) (by omega) (by omega)
                      | n + 3 => omega

end IndSat.Gm
