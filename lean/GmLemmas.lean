/-
  Universal structural lemmas for `Gm m`:
    1. `mkV` equality and adjacency characterization.
    2. Block-distance step bound => `m ≤ 4t - 1` is necessary for `C_{2t}`-add-sat.
    3. Explicit induced `C_m` (kills `m = 2t`) and induced `C_{2m}` (kills `m = t`).
-/

import Gm

namespace IndSat.Gm

/-- Two vertices `mkV m hm i a b` and `mkV m hm j c d` are equal iff `i % m = j % m ∧ a = c ∧ b = d`. -/
theorem mkV_eq_iff {m : Nat} (hm : m ≥ 3) (i j : Nat) (a b c d : Bool) :
    mkV m hm i a b = mkV m hm j c d ↔ i % m = j % m ∧ a = c ∧ b = d := by
  simp only [mkV, Prod.mk.injEq, Fin.mk.injEq]

/-- Adjacency of `mkV` vertices in terms of `Nat` mod `m`. -/
theorem adj_mkV_iff {m : Nat} (hm : m ≥ 3) (i j : Nat) (a b c d : Bool) :
    (Gm m hm).adj (mkV m hm i a b) (mkV m hm j c d) ↔
      (j % m = i % m ∧ c = a ∧ d = !b) ∨
      (j % m = (i + 1) % m ∧ b = c) ∨
      (i % m = (j + 1) % m ∧ d = a) := by
  simp only [Gm, gmAdj, mkV, nextI, Fin.mk.injEq, Nat.mod_add_mod]

/-- When `i < m` and `j < m`, equality is just `i = j`. -/
theorem adj_mkV_lt_iff {m : Nat} (hm : m ≥ 3) {i j : Nat} (hi : i < m) (hj : j < m)
    (a b c d : Bool) :
    (Gm m hm).adj (mkV m hm i a b) (mkV m hm j c d) ↔
      (j = i ∧ c = a ∧ d = !b) ∨
      (j = (i + 1) % m ∧ b = c) ∨
      (i = (j + 1) % m ∧ d = a) := by
  rw [adj_mkV_iff, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]

/-- Each edge of `Gm m` changes `cdist x _` by at most `±1` mod `m`. -/
theorem cdist_add_step {m : Nat} (hm : m ≥ 3) {u v : GmV m}
    (h : (Gm m hm).adj u v) (x : Fin m) :
    (cdist hm x v.1 = cdist hm x u.1) ∨
    (cdist hm x v.1 = (cdist hm x u.1 + 1) % m) ∨
    (cdist hm x v.1 = (cdist hm x u.1 + m - 1) % m) := by
  rcases u with ⟨i, a, b⟩
  rcases v with ⟨j, c, d⟩
  dsimp only
  rcases h with ⟨hji, _, _⟩ | ⟨hj', _⟩ | ⟨hi', _⟩
  · subst j; left; rfl
  · subst j; right; left
    have h1 := shiftI_cdist hm x (nextI hm i)
    have h2 := shiftI_cdist hm x i
    rw [shiftI_nextI hm _ i, h2] at h1
    exact (congrArg Fin.val h1).symm
  · subst i; right; right
    have h1 := shiftI_cdist hm x j
    have h2 := shiftI_cdist hm x (nextI hm j)
    have hp : prevI hm (shiftI hm ⟨(m - x.val) % m, Nat.mod_lt _ (by omega)⟩ (nextI hm j)) =
              shiftI hm ⟨(m - x.val) % m, Nat.mod_lt _ (by omega)⟩ j := by
      rw [shiftI_nextI hm _ j, prevI_nextI hm]
    rw [h1, h2] at hp
    exact (congrArg Fin.val hp).symm

/-- Necessary upper bound: `m ≥ 4 * t` implies `Gm m` is NOT `C_{2t}`-addition-saturated
    because `0^{00}` and `(2t)^{00}` have graph distance `≥ 2t > 2t - 1`. -/
theorem not_addSat_of_ge_four_t {m t : Nat} (hm : m ≥ 3) (ht : t ≥ 2) (hmt : m ≥ 4 * t) :
    ¬ (Gm m hm).IsInducedSaturated (2 * t) := by
  intro ⟨_, hfree, hadd, _⟩
  let u := mkV m hm 0 false false
  let v := mkV m hm (2 * t) false false
  have hne : u ≠ v := by
    intro h
    have hv := (mkV_eq_iff hm 0 (2 * t) false false false false).mp h
    rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hna : ¬ (Gm m hm).adj u v := by
    rw [adj_mkV_lt_iff hm (by omega) (by omega)]
    rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < m), Nat.mod_eq_of_lt (by omega : 2 * t + 1 < m)]
    omega
  rcases hadd u v hne hna with ⟨f, _, hinj, hadj⟩
  -- Both `u` and `v` must appear on the induced cycle in `G + uv`
  have h_exists_u : ∃ p : Fin (2 * t), f p = u :=
    Classical.byContradiction fun hn =>
      have hno : ∀ p, f p ≠ u := fun p hp => hn ⟨p, hp⟩
      hfree ⟨f, by omega, hinj, fun i j => by
        have := hadj i j
        simp only [SimpleGraph.addEdge, hno i, hno j, false_and, and_false, or_self, or_false] at this
        exact this⟩
  have h_exists_v : ∃ q : Fin (2 * t), f q = v :=
    Classical.byContradiction fun hn =>
      have hno : ∀ q, f q ≠ v := fun q hq => hn ⟨q, hq⟩
      hfree ⟨f, by omega, hinj, fun i j => by
        have := hadj i j
        simp only [SimpleGraph.addEdge, hno i, hno j, false_and, and_false, or_self, or_false] at this
        exact this⟩
  rcases h_exists_u with ⟨p, hp⟩
  rcases h_exists_v with ⟨q, hq⟩
  have h_arc_adj : SimpleGraph.cycAdj (2 * t) p q :=
    (hadj p q).mp (Or.inr ⟨fun heq => hne (by rw [← hp, ← hq, heq]), Or.inl ⟨hp, hq⟩⟩)
  -- Walk the complementary arc of length `2t - 1` from `p` to `q` inside `Gm m hm`
  let fwd : Bool := decide ((p.val + 1) % (2 * t) = q.val)
  let step : Nat → Fin (2 * t) := fun s =>
    if fwd then
      ⟨(p.val + 2 * t - s) % (2 * t), Nat.mod_lt _ (by omega)⟩
    else
      ⟨(p.val + s) % (2 * t), Nat.mod_lt _ (by omega)⟩
  have hstep0 : step 0 = p := Fin.ext (by
    dsimp only [step]
    by_cases hf : fwd = true
    · simp [hf, Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]
    · simp [hf, Nat.mod_eq_of_lt p.isLt])
  have hstep_last : step (2 * t - 1) = q := by
    apply Fin.ext
    dsimp only [step]
    have hp_lt := p.isLt; have hq_lt := q.isLt
    by_cases hf : fwd = true
    · simp only [hf, ↓reduceIte]
      have hfwd : (p.val + 1) % (2 * t) = q.val := of_decide_eq_true hf
      have : p.val + 2 * t - (2 * t - 1) = p.val + 1 := by omega
      rw [this, hfwd]
    · simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hnfwd : (p.val + 1) % (2 * t) ≠ q.val :=
        of_decide_eq_false (Bool.eq_false_iff.mpr hf)
      have hback : (q.val + 1) % (2 * t) = p.val := by
        rcases h_arc_adj with h | h
        · exact (hnfwd h).elim
        · exact h
      by_cases hq0 : q.val + 1 < 2 * t
      · rw [Nat.mod_eq_of_lt hq0] at hback
        rw [show p.val + (2 * t - 1) = q.val + 2 * t by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hq_lt]
      · rw [show q.val + 1 = 2 * t by omega, Nat.mod_self] at hback
        rw [← hback, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  have hinj_step : ∀ a b, a < 2 * t → b < 2 * t → step a = step b → a = b := by
    intro a b ha hb hab
    have hv := congrArg Fin.val hab
    dsimp only [step] at hv
    have hp_lt := p.isLt
    have mod_eq_imp : ∀ x y : Nat, x < 4 * t → y < 4 * t → x % (2 * t) = y % (2 * t) →
        x = y ∨ x = y + 2 * t ∨ y = x + 2 * t := fun x y hx hy hxy => by
      have mod_cases : ∀ z : Nat, z < 4 * t →
          (z < 2 * t ∧ z % (2 * t) = z) ∨ (2 * t ≤ z ∧ z % (2 * t) = z - 2 * t) := fun z hz => by
        by_cases h1 : z < 2 * t
        · left; exact ⟨h1, Nat.mod_eq_of_lt h1⟩
        · right; exact ⟨by omega, by
            rw [Nat.mod_eq_sub_mod (by omega : 2 * t ≤ z), Nat.mod_eq_of_lt (by omega)]⟩
      rcases mod_cases x hx with ⟨_, hx2⟩ | ⟨_, hx2⟩ <;>
      rcases mod_cases y hy with ⟨_, hy2⟩ | ⟨_, hy2⟩ <;> omega
    by_cases hf : fwd = true
    · simp only [hf, ↓reduceIte] at hv
      have := mod_eq_imp (p.val + 2 * t - a) (p.val + 2 * t - b) (by omega) (by omega) hv
      omega
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hv
      have := mod_eq_imp (p.val + a) (p.val + b) (by omega) (by omega) hv
      omega
  have hstep_adj : ∀ s, s < 2 * t - 1 → (Gm m hm).adj (f (step s)) (f (step (s + 1))) := by
    intro s hs
    have : (⟨(p.val + 2 * t - (s + 1)) % (2 * t), Nat.mod_lt _ (by omega)⟩ : Fin (2 * t)).val =
           (p.val + 2 * t - (s + 1)) % (2 * t) := rfl
    have hstep_b : (p.val + 2 * t - s) % (2 * t) =
                   ((p.val + 2 * t - (s + 1)) % (2 * t) + 1) % (2 * t) := by
      rw [Nat.mod_add_mod, show p.val + 2 * t - (s + 1) + 1 = p.val + 2 * t - s by omega]
    have hstep_f : (p.val + (s + 1)) % (2 * t) =
                   ((p.val + s) % (2 * t) + 1) % (2 * t) := by
      rw [Nat.mod_add_mod, show p.val + s + 1 = p.val + (s + 1) by omega]
    have hcyc : SimpleGraph.cycAdj (2 * t) (step s) (step (s + 1)) := by
      unfold SimpleGraph.cycAdj
      dsimp only [step]
      by_cases hf : fwd = true
      · simp only [hf, ↓reduceIte]; right; exact hstep_b.symm
      · simp only [hf, Bool.false_eq_true, ↓reduceIte]; left; exact hstep_f.symm
    have hne_uv : ¬ ((f (step s) = u ∧ f (step (s + 1)) = v) ∨
                     (f (step s) = v ∧ f (step (s + 1)) = u)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have e1 := hinj_step s 0 (by omega) (by omega) ((hinj _ _ (h1.trans hp.symm)).trans hstep0.symm)
        have e2 := hinj_step (s + 1) (2 * t - 1) (by omega) (by omega)
          ((hinj _ _ (h2.trans hq.symm)).trans hstep_last.symm)
        omega
      · have e1 := hinj_step s (2 * t - 1) (by omega) (by omega)
          ((hinj _ _ (h1.trans hq.symm)).trans hstep_last.symm)
        have e2 := hinj_step (s + 1) 0 (by omega) (by omega)
          ((hinj _ _ (h2.trans hp.symm)).trans hstep0.symm)
        omega
    rcases (hadj (step s) (step (s + 1))).mpr hcyc with hgm | ⟨_, huv⟩
    · exact hgm
    · exact (hne_uv huv).elim
  -- Induct on `s`: `cdist 0 (f (step s)).1 ≤ s ∨ m - s ≤ cdist 0 (f (step s)).1`
  have hbound : ∀ s, s ≤ 2 * t - 1 →
      cdist hm ⟨0, by omega⟩ (f (step s)).1 ≤ s ∨
      m - s ≤ cdist hm ⟨0, by omega⟩ (f (step s)).1 := by
    intro s
    induction s with
    | zero =>
      intro _
      left
      rw [hstep0, hp]
      change cdist hm ⟨0, by omega⟩ ⟨0, by omega⟩ ≤ 0
      rw [cdist_self]; exact Nat.le_refl 0
    | succ s ih =>
      intro hs
      have hprev := ih (by omega)
      have hstep := cdist_add_step hm (hstep_adj s (by omega)) ⟨0, by omega⟩
      have hlt_c : cdist hm ⟨0, by omega⟩ (f (step s)).1 < m := Nat.mod_lt _ (by omega)
      rcases hstep with h | h | h
      · rw [h]; rcases hprev with h1 | h2
        · left; omega
        · right; omega
      · rw [h]; rcases hprev with h1 | h2
        · left; rw [Nat.mod_eq_of_lt (by omega)]; omega
        · by_cases hw : cdist hm ⟨0, by omega⟩ (f (step s)).1 + 1 < m
          · rw [Nat.mod_eq_of_lt hw]; right; omega
          · rw [show cdist hm ⟨0, by omega⟩ (f (step s)).1 + 1 = m by omega, Nat.mod_self]
            left; omega
      · rw [h]; rcases hprev with h1 | h2
        · by_cases hz : cdist hm ⟨0, by omega⟩ (f (step s)).1 = 0
          · rw [hz, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; right; omega
          · rw [show cdist hm ⟨0, by omega⟩ (f (step s)).1 + m - 1 =
                    (cdist hm ⟨0, by omega⟩ (f (step s)).1 - 1) + m by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            left; omega
        · rw [show cdist hm ⟨0, by omega⟩ (f (step s)).1 + m - 1 =
                  (cdist hm ⟨0, by omega⟩ (f (step s)).1 - 1) + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          right; omega
  have hfinal := hbound (2 * t - 1) (Nat.le_refl _)
  rw [hstep_last, hq] at hfinal
  have hcd_v : cdist hm ⟨0, by omega⟩ (mkV m hm (2 * t) false false).1 = 2 * t := by
    simp only [cdist, mkV, Nat.mod_eq_of_lt (show 2 * t < m by omega), Nat.sub_zero,
      Nat.add_mod_right]
  rw [hcd_v] at hfinal
  omega

/-- `Gm m` always contains an induced `C_m` for all `m ≥ 4`: `0^{00}, 1^{00}, ..., (m-1)^{00}`. -/
theorem hasInducedCycle_m {m : Nat} (hm : m ≥ 4) :
    (Gm m (by omega)).HasInducedCycle m := by
  let f : Fin m → GmV m := fun i => (i, false, false)
  refine ⟨f, by omega, fun i j h => congrArg Prod.fst h, ?_⟩
  intro i j
  simp only [f, Gm, gmAdj, SimpleGraph.cycAdj, nextI, Bool.not_false, Bool.false_eq_true,
    and_false, false_or, and_true]
  constructor
  · rintro (hj | hi)
    · left; exact (congrArg Fin.val hj).symm
    · right; exact (congrArg Fin.val hi).symm
  · rintro (hi | hj)
    · left; exact Fin.ext hi.symm
    · right; exact Fin.ext hj.symm

/-- `Gm m` always contains an induced `C_{2m}` for all `m ≥ 3`:
    `0^{00}, ..., (m-2)^{00}, (m-1)^{01}, 0^{11}, ..., (m-2)^{11}, (m-1)^{10}`. -/
theorem hasInducedCycle_two_m {m : Nat} (hm : m ≥ 3) :
    (Gm m hm).HasInducedCycle (2 * m) := by
  let f : Fin (2 * m) → GmV m := fun p =>
    have hp := p.isLt
    if h1 : p.val < m - 1 then (⟨p.val, by omega⟩, false, false)
    else if h2 : p.val = m - 1 then (⟨m - 1, by omega⟩, false, true)
    else if h3 : p.val < 2 * m - 1 then (⟨p.val - m, by have := p.isLt; omega⟩, true, true)
    else (⟨m - 1, by omega⟩, true, false)
  have hf_eq : ∀ p : Fin (2 * m),
      (∃ h : p.val < m - 1, f p = (⟨p.val, by omega⟩, false, false)) ∨
      (p.val = m - 1 ∧ f p = (⟨m - 1, by omega⟩, false, true)) ∨
      (∃ h : m ≤ p.val ∧ p.val < 2 * m - 1, f p = (⟨p.val - m, by omega⟩, true, true)) ∨
      (p.val = 2 * m - 1 ∧ f p = (⟨m - 1, by omega⟩, true, false)) := fun p => by
    have hp := p.isLt
    dsimp only [f]
    by_cases h1 : p.val < m - 1
    · left; exact ⟨h1, by simp [h1]⟩
    · by_cases h2 : p.val = m - 1
      · right; left; exact ⟨h2, by simp [h2]⟩
      · by_cases h3 : p.val < 2 * m - 1
        · right; right; left; exact ⟨⟨by omega, h3⟩, by simp [h1, h2, h3]⟩
        · right; right; right; exact ⟨by omega, by simp [h1, h2, h3]⟩
  have hmod_lt : ∀ a : Nat, a + 1 < m → (a + 1) % m = a + 1 := fun _ h => Nat.mod_eq_of_lt h
  have hmod_eq : ∀ a : Nat, a + 1 = m → (a + 1) % m = 0 := fun _ h => by rw [h, Nat.mod_self]
  have hcyc_lt : ∀ i j : Fin (2 * m), i.val < j.val →
      (SimpleGraph.cycAdj (2 * m) i j ↔ i.val + 1 = j.val ∨ (i.val = 0 ∧ j.val = 2 * m - 1)) := by
    intro i j hlt
    rw [← SimpleGraph.pathAdj_or_ends_iff_cycAdj (by omega) i j]
    unfold SimpleGraph.pathAdj; omega
  refine ⟨f, by omega, ?_, ?_⟩
  · refine SimpleGraph.inj_of_lt fun i j hlt heq => ?_
    rcases hf_eq i with ⟨hi, hfi⟩ | ⟨hi, hfi⟩ | ⟨⟨hi1, hi2⟩, hfi⟩ | ⟨hi, hfi⟩ <;>
    rcases hf_eq j with ⟨hj, hfj⟩ | ⟨hj, hfj⟩ | ⟨⟨hj1, hj2⟩, hfj⟩ | ⟨hj, hfj⟩ <;>
    (rw [hfi, hfj] at heq; simp only [Prod.mk.injEq, Fin.mk.injEq] at heq; try omega)
    all_goals cases heq.2.1 <;> cases heq.2.2
  · refine SimpleGraph.adj_iff_of_lt SimpleGraph.cycAdj_symm
      (SimpleGraph.cycAdj_irrefl (by omega)) fun i j hlt => ?_
    rw [hcyc_lt i j hlt]
    rcases hf_eq i with ⟨hi, hfi⟩ | ⟨hi, hfi⟩ | ⟨⟨hi1, hi2⟩, hfi⟩ | ⟨hi, hfi⟩ <;>
    rcases hf_eq j with ⟨hj, hfj⟩ | ⟨hj, hfj⟩ | ⟨⟨hj1, hj2⟩, hfj⟩ | ⟨hj, hfj⟩ <;>
    (rw [hfi, hfj]; simp only [Gm, gmAdj, nextI, Fin.mk.injEq, Bool.false_eq_true,
        Bool.true_eq_false, Bool.not_false, Bool.not_true, and_false, and_true,
        or_false, false_or])
    all_goals
      try rw [hmod_lt _ (by omega)]
      try rw [hmod_lt _ (by omega)]
      try rw [hmod_eq _ (by omega)]
      try rw [hmod_eq _ (by omega)]
      constructor <;> intro h <;> (try rcases h with h | h) <;> omega

/-- Helper: `m = 2 * t` fails `C_{2t}`-freeness for all `t ≥ 2`. -/
theorem not_free_two_t {t : Nat} (ht : t ≥ 2) :
    ¬ (Gm (2 * t) (by omega)).IsInducedSaturated (2 * t) := by
  intro ⟨_, hfree, _, _⟩
  exact hfree (hasInducedCycle_m (by omega))

/-- Helper: `m = t` fails `C_{2t}`-freeness for all `t ≥ 3`. -/
theorem not_free_t {t : Nat} (ht : t ≥ 3) :
    ¬ (Gm t (by omega)).IsInducedSaturated (2 * t) := by
  intro ⟨_, hfree, _, _⟩
  exact hfree (hasInducedCycle_two_m (by omega))

end IndSat.Gm
