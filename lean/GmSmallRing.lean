/-
  Lemma 4.2 (Short-Ring Failure):
  For every `t ≥ 4` and `3 ≤ m ≤ t - 1`, there is NO induced path of length `2*t - 1`
  (i.e. `2*t` vertices) between `0^{00}` and `0^{11}` in `Gm m`.
  Hence `Gm m` fails `C_{2t}`-addition-saturation.
-/

import GmFree
import GmCerts

namespace IndSat.Gm

/-- Helper: in any `InducedSub` representing a path (`isCycle = false`),
    every internal vertex (`p.val ≠ 0 ∧ p.val ≠ k - 1`) has degree `2`,
    and the endpoints (`p.val = 0` or `p.val = k - 1`) have degree `1`. -/
private theorem sum_deg_inS_path {m k : Nat} {hm : m ≥ 3}
    (S : InducedSub m k hm false) (u : GmV m) (hu : S.inS u = true) :
    countRange 5 (fun j => match (neighbors m hm u)[j]? with
      | some w => S.inS w
      | none => false) =
      if u = S.f ⟨0, by have := S.hk; omega⟩ ∨
         u = S.f ⟨k - 1, by have := S.hk; omega⟩ then 1 else 2 := by
  rcases (S.inS_iff u).mp hu with ⟨p, hp⟩
  have hk := S.hk
  have hp' := p.isLt
  have hnd := neighbors_nodup m hm u
  have hlen := neighbors_length m hm u
  have h_inj : ∀ {α} (l : List α), l.Nodup → ∀ (a b : Nat) (ha : a < l.length) (hb : b < l.length),
      l[a] = l[b] → a = b := by
    intro α l hnd' a b ha hb hab
    have hpw := List.pairwise_iff_getElem.mp hnd'
    rcases Nat.lt_trichotomy a b with hlt | he | hgt
    · exact (hpw a b ha hb hlt hab).elim
    · exact he
    · exact (hpw b a hb ha hgt hab.symm).elim
  have h_get : ∀ j (hj : j < 5),
      ((match (neighbors m hm u)[j]? with | some w => S.inS w | none => false) = true ↔
       (Gm m hm).adj u ((neighbors m hm u)[j]'(by rw [hlen]; exact hj)) ∧
       S.inS ((neighbors m hm u)[j]'(by rw [hlen]; exact hj)) = true) := by
    intro j hj
    rw [List.getElem?_eq_getElem (by rw [hlen]; exact hj)]
    exact ⟨fun hs => ⟨(mem_neighbors_iff m hm u _).mp (List.getElem_mem _), hs⟩, fun h => h.2⟩
  have h_find : ∀ x : GmV m, x ∈ neighbors m hm u →
      ∃ j, ∃ (hj : j < 5), (neighbors m hm u)[j]'(by rw [hlen]; exact hj) = x := by
    intro x hx
    rcases List.getElem_of_mem hx with ⟨j, hj, heq⟩
    exact ⟨j, by omega, heq⟩
  have hadj_path : ∀ w : GmV m,
      ((Gm m hm).adj u w ∧ S.inS w = true) ↔
        ∃ q : Fin k, (p.val + 1 = q.val ∨ q.val + 1 = p.val) ∧ w = S.f q := by
    intro w
    constructor
    · rintro ⟨hadj, hw⟩
      rcases (S.inS_iff w).mp hw with ⟨q, hq⟩
      have := (S.adj_iff p q).mp (by rwa [hp, hq])
      simp only [Bool.false_eq_true, ↓reduceIte, SimpleGraph.pathAdj] at this
      exact ⟨q, this, hq.symm⟩
    · rintro ⟨q, hpa, rfl⟩
      refine ⟨?_, (S.inS_iff _).mpr ⟨q, rfl⟩⟩
      rw [← hp]; apply (S.adj_iff p q).mpr
      simp only [Bool.false_eq_true, ↓reduceIte, SimpleGraph.pathAdj]
      exact hpa
  by_cases h0 : p.val = 0
  · have hu_eq : u = S.f ⟨0, by omega⟩ := by rw [← hp]; congr 1; exact Fin.ext h0
    rw [if_pos (Or.inl hu_eq)]
    let q1 : Fin k := ⟨1, by omega⟩
    have hdeg1 : ∀ w, ((Gm m hm).adj u w ∧ S.inS w = true) ↔ w = S.f q1 := by
      intro w; rw [hadj_path]
      constructor
      · rintro ⟨q, hpa, rfl⟩; congr 1; exact Fin.ext (by dsimp [q1]; omega)
      · rintro rfl; exact ⟨q1, Or.inl (by dsimp [q1]; omega), rfl⟩
    have hmem1 : S.f q1 ∈ neighbors m hm u :=
      (mem_neighbors_iff m hm u _).mpr ((hdeg1 _).mpr rfl).1
    rcases h_find (S.f q1) hmem1 with ⟨j1, hj1, he1⟩
    have hsum : countRange 5 (fun j => match (neighbors m hm u)[j]? with
        | some w => S.inS w | none => false) =
        sumRange 5 (fun j => if j = j1 then 1 else 0) :=
      sumRange_congr fun j hj => by
        by_cases h1 : j = j1
        · subst h1
          have ht : (match (neighbors m hm u)[j]? with | some w => S.inS w | none => false) = true :=
            (h_get j hj).mpr ((hdeg1 _).mpr he1)
          simp [ht]
        · have hf : (match (neighbors m hm u)[j]? with | some w => S.inS w | none => false) = false := by
            cases hc : (match (neighbors m hm u)[j]? with | some w => S.inS w | none => false)
            · rfl
            · have eq1 := (hdeg1 _).mp ((h_get j hj).mp hc)
              exact (h1 (h_inj _ hnd j j1 (by omega) (by omega) (eq1.trans he1.symm))).elim
          simp [hf, h1]
    rw [hsum, sumRange_single hj1 (fun i _ h => if_neg h), if_pos rfl]
  · by_cases hlast : p.val = k - 1
    · have hu_eq : u = S.f ⟨k - 1, by omega⟩ := by rw [← hp]; congr 1; exact Fin.ext hlast
      rw [if_pos (Or.inr hu_eq)]
      let q1 : Fin k := ⟨k - 2, by omega⟩
      have hdeg1 : ∀ w, ((Gm m hm).adj u w ∧ S.inS w = true) ↔ w = S.f q1 := by
        intro w; rw [hadj_path]
        constructor
        · rintro ⟨q, hpa, rfl⟩; congr 1; exact Fin.ext (by have := q.isLt; dsimp [q1]; omega)
        · rintro rfl; exact ⟨q1, Or.inr (by dsimp [q1]; omega), rfl⟩
      have hmem1 : S.f q1 ∈ neighbors m hm u :=
        (mem_neighbors_iff m hm u _).mpr ((hdeg1 _).mpr rfl).1
      rcases h_find (S.f q1) hmem1 with ⟨j1, hj1, he1⟩
      have hsum : countRange 5 (fun j => match (neighbors m hm u)[j]? with
          | some w => S.inS w | none => false) =
          sumRange 5 (fun j => if j = j1 then 1 else 0) :=
        sumRange_congr fun j hj => by
          by_cases h1 : j = j1
          · subst h1
            have ht : (match (neighbors m hm u)[j]? with | some w => S.inS w | none => false) = true :=
              (h_get j hj).mpr ((hdeg1 _).mpr he1)
            simp [ht]
          · have hf : (match (neighbors m hm u)[j]? with | some w => S.inS w | none => false) = false := by
              cases hc : (match (neighbors m hm u)[j]? with | some w => S.inS w | none => false)
              · rfl
              · have eq1 := (hdeg1 _).mp ((h_get j hj).mp hc)
                exact (h1 (h_inj _ hnd j j1 (by omega) (by omega) (eq1.trans he1.symm))).elim
            simp [hf, h1]
      rw [hsum, sumRange_single hj1 (fun i _ h => if_neg h), if_pos rfl]
    · have hne_ends : ¬ (u = S.f ⟨0, by omega⟩ ∨ u = S.f ⟨k - 1, by omega⟩) := by
        rintro (he | he)
        · have := congrArg Fin.val (S.inj _ _ (hp.trans he)); exact h0 this
        · have := congrArg Fin.val (S.inj _ _ (hp.trans he)); exact hlast this
      rw [if_neg hne_ends]
      let q1 : Fin k := ⟨p.val + 1, by omega⟩
      let q2 : Fin k := ⟨p.val - 1, by omega⟩
      have hne_q : q1 ≠ q2 := fun h => by have := congrArg Fin.val h; dsimp [q1, q2] at this; omega
      have hne_w : S.f q1 ≠ S.f q2 := fun h => hne_q (S.inj _ _ h)
      have hdeg2 : ∀ w, ((Gm m hm).adj u w ∧ S.inS w = true) ↔ w = S.f q1 ∨ w = S.f q2 := by
        intro w; rw [hadj_path]
        constructor
        · rintro ⟨q, hpa | hpa, rfl⟩
          · left; congr 1; exact Fin.ext (by dsimp [q1]; omega)
          · right; congr 1; exact Fin.ext (by dsimp [q2]; omega)
        · rintro (rfl | rfl)
          · exact ⟨q1, Or.inl rfl, rfl⟩
          · exact ⟨q2, Or.inr (by dsimp [q2]; omega), rfl⟩
      have hw1 : S.f q1 ∈ neighbors m hm u :=
        (mem_neighbors_iff m hm u _).mpr ((hdeg2 _).mpr (Or.inl rfl)).1
      have hw2 : S.f q2 ∈ neighbors m hm u :=
        (mem_neighbors_iff m hm u _).mpr ((hdeg2 _).mpr (Or.inr rfl)).1
      rcases h_find (S.f q1) hw1 with ⟨j1, hj1, he1⟩
      rcases h_find (S.f q2) hw2 with ⟨j2, hj2, he2⟩
      have hne_j : j1 ≠ j2 := fun h => hne_w (by subst h; rw [← he1, he2])
      have hsum : countRange 5 (fun j => match (neighbors m hm u)[j]? with
          | some w => S.inS w | none => false) =
          sumRange 5 (fun j => (if j = j1 then 1 else 0) + (if j = j2 then 1 else 0)) :=
        sumRange_congr fun j hj => by
          by_cases h1 : j = j1
          · subst h1
            have ht : (match (neighbors m hm u)[j]? with | some w => S.inS w | none => false) = true :=
              (h_get j hj).mpr ((hdeg2 _).mpr (Or.inl he1))
            simp [ht, hne_j]
          · by_cases h2 : j = j2
            · subst h2
              have ht : (match (neighbors m hm u)[j]? with | some w => S.inS w | none => false) = true :=
                (h_get j hj).mpr ((hdeg2 _).mpr (Or.inr he2))
              simp [ht, h1]
            · have hf : (match (neighbors m hm u)[j]? with | some w => S.inS w | none => false) = false := by
                cases hc : (match (neighbors m hm u)[j]? with | some w => S.inS w | none => false)
                · rfl
                · rcases (hdeg2 _).mp ((h_get j hj).mp hc) with eq1 | eq2
                  · exact (h1 (h_inj _ hnd j j1 (by omega) (by omega) (eq1.trans he1.symm))).elim
                  · exact (h2 (h_inj _ hnd j j2 (by omega) (by omega) (eq2.trans he2.symm))).elim
              simp [hf, h1, h2]
      rw [hsum, sumRange_add,
          sumRange_single hj1 (fun i _ h => if_neg h), if_pos rfl,
          sumRange_single hj2 (fun i _ h => if_neg h), if_pos rfl]

/-- Clean degree expansion at `mkV m hm i a b` in any induced path from `0^{00}` to `0^{11}`. -/
private theorem deg_mkV_path {m k : Nat} {hm : m ≥ 3}
    (S : InducedSub m k hm false)
    (h0 : S.f ⟨0, by have := S.hk; omega⟩ = mkV m hm 0 false false)
    (hl : S.f ⟨k - 1, by have := S.hk; omega⟩ = mkV m hm 0 true true)
    (i : Nat) (a b : Bool) (hu : S.inS (mkV m hm i a b) = true) :
    (if S.inS (mkV m hm i a (!b)) then 1 else 0) +
    (if S.inS (mkV m hm (i + 1) b false) then 1 else 0) +
    (if S.inS (mkV m hm (i + 1) b true) then 1 else 0) +
    (if S.inS (mkV m hm (i + m - 1) false a) then 1 else 0) +
    (if S.inS (mkV m hm (i + m - 1) true a) then 1 else 0) =
      if i % m = 0 ∧ ((a = false ∧ b = false) ∨ (a = true ∧ b = true)) then 1 else 2 := by
  have h := sum_deg_inS_path S (mkV m hm i a b) hu
  rw [h0, hl] at h
  have hcond : (mkV m hm i a b = mkV m hm 0 false false ∨ mkV m hm i a b = mkV m hm 0 true true) ↔
               (i % m = 0 ∧ ((a = false ∧ b = false) ∨ (a = true ∧ b = true))) := by
    rw [mkV_eq_iff hm, mkV_eq_iff hm]
    simp only [Nat.zero_mod]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1, Or.inl ⟨h2, h3⟩⟩
      · exact ⟨h1, Or.inr ⟨h2, h3⟩⟩
    · rintro ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
      · left; exact ⟨h1, h2, h3⟩
      · right; exact ⟨h1, h2, h3⟩
  simp only [hcond] at h
  have hprev : ((i % m + m - 1) % m) = (i + m - 1) % m := by
    have hi := Nat.mod_lt i (show 0 < m by omega)
    have hdm : i = (i / m) * m + i % m := by rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
    have heq : i + m - 1 = (i % m + m - 1) + (i / m) * m := by omega
    have := congrArg (· % m) heq
    rw [Nat.add_mul_mod_self_right] at this
    exact this.symm
  simp only [countRange, sumRange, neighbors, mkV, nextI, prevI,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Nat.mod_add_mod, Nat.zero_add,
    hprev] at h ⊢
  exact h

/-- Block handshaking for any induced path `S` from `0^{00}` to `0^{11}`. -/
private theorem block_handshake_path {m k : Nat} {hm : m ≥ 3}
    (S : InducedSub m k hm false)
    (h0 : S.f ⟨0, by have := S.hk; omega⟩ = mkV m hm 0 false false)
    (hl : S.f ⟨k - 1, by have := S.hk; omega⟩ = mkV m hm 0 true true)
    (i : Nat) :
    2 * S.bCnt i = S.cCnt (i + m - 1) + S.cCnt i + 2 * S.mCnt i + (if i % m = 0 then 2 else 0) := by
  have hin00 : S.inS (mkV m hm 0 false false) = true := (S.inS_iff _).mpr ⟨⟨0, by have := S.hk; omega⟩, h0⟩
  have hin11 : S.inS (mkV m hm 0 true true) = true := (S.inS_iff _).mpr ⟨⟨k - 1, by have := S.hk; omega⟩, hl⟩
  have hdeg_v : ∀ (a b : Bool),
      (if S.inS (mkV m hm i a b) then
        (if i % m = 0 ∧ ((a = false ∧ b = false) ∨ (a = true ∧ b = true)) then 1 else 2) else 0) =
      (if S.inS (mkV m hm i a b) && S.inS (mkV m hm i a (!b)) then 1 else 0) +
      (if S.inS (mkV m hm i a b) && S.inS (mkV m hm (i + 1) b false) then 1 else 0) +
      (if S.inS (mkV m hm i a b) && S.inS (mkV m hm (i + 1) b true) then 1 else 0) +
      (if S.inS (mkV m hm (i + m - 1) false a) && S.inS (mkV m hm i a b) then 1 else 0) +
      (if S.inS (mkV m hm (i + m - 1) true a) && S.inS (mkV m hm i a b) then 1 else 0) := by
    intro a b
    cases hu : S.inS (mkV m hm i a b)
    · simp
    · have h := deg_mkV_path S h0 hl i a b hu
      simp only [hu, Bool.true_and, Bool.and_true, ↓reduceIte] at h ⊢
      exact h.symm
  have h00 := hdeg_v false false
  have h01 := hdeg_v false true
  have h10 := hdeg_v true false
  have h11 := hdeg_v true true
  have hmk_step : ∀ a b : Bool, mkV m hm (i + m - 1 + 1) a b = mkV m hm i a b := fun a b =>
    (mkV_eq_iff hm _ _ _ _ _ _).mpr
      ⟨by rw [show i + m - 1 + 1 = i + m by omega, Nat.add_mod_right], rfl, rfl⟩
  have h_m01 : (S.inS (mkV m hm i false true) && S.inS (mkV m hm i false false)) =
               (S.inS (mkV m hm i false false) && S.inS (mkV m hm i false true)) := by
    cases S.inS (mkV m hm i false true) <;> cases S.inS (mkV m hm i false false) <;> rfl
  have h_m11 : (S.inS (mkV m hm i true true) && S.inS (mkV m hm i true false)) =
               (S.inS (mkV m hm i true false) && S.inS (mkV m hm i true true)) := by
    cases S.inS (mkV m hm i true true) <;> cases S.inS (mkV m hm i true false) <;> rfl
  simp only [Bool.not_false, Bool.not_true, hmk_step, h_m01, h_m11] at h00 h01 h10 h11
  have h00' : (if S.inS (mkV m hm i false false) then (if i % m = 0 then 1 else 2) else 0) =
      (if S.inS (mkV m hm i false false) && S.inS (mkV m hm i false true) then 1 else 0) +
      (if S.inS (mkV m hm i false false) && S.inS (mkV m hm (i + 1) false false) then 1 else 0) +
      (if S.inS (mkV m hm i false false) && S.inS (mkV m hm (i + 1) false true) then 1 else 0) +
      (if S.inS (mkV m hm (i + m - 1) false false) && S.inS (mkV m hm i false false) then 1 else 0) +
      (if S.inS (mkV m hm (i + m - 1) true false) && S.inS (mkV m hm i false false) then 1 else 0) := by
    simpa using h00
  have h01' : (if S.inS (mkV m hm i false true) then 2 else 0) =
      (if S.inS (mkV m hm i false false) && S.inS (mkV m hm i false true) then 1 else 0) +
      (if S.inS (mkV m hm i false true) && S.inS (mkV m hm (i + 1) true false) then 1 else 0) +
      (if S.inS (mkV m hm i false true) && S.inS (mkV m hm (i + 1) true true) then 1 else 0) +
      (if S.inS (mkV m hm (i + m - 1) false false) && S.inS (mkV m hm i false true) then 1 else 0) +
      (if S.inS (mkV m hm (i + m - 1) true false) && S.inS (mkV m hm i false true) then 1 else 0) := by
    simpa using h01
  have h10' : (if S.inS (mkV m hm i true false) then 2 else 0) =
      (if S.inS (mkV m hm i true false) && S.inS (mkV m hm i true true) then 1 else 0) +
      (if S.inS (mkV m hm i true false) && S.inS (mkV m hm (i + 1) false false) then 1 else 0) +
      (if S.inS (mkV m hm i true false) && S.inS (mkV m hm (i + 1) false true) then 1 else 0) +
      (if S.inS (mkV m hm (i + m - 1) false true) && S.inS (mkV m hm i true false) then 1 else 0) +
      (if S.inS (mkV m hm (i + m - 1) true true) && S.inS (mkV m hm i true false) then 1 else 0) := by
    simpa using h10
  have h11' : (if S.inS (mkV m hm i true true) then (if i % m = 0 then 1 else 2) else 0) =
      (if S.inS (mkV m hm i true false) && S.inS (mkV m hm i true true) then 1 else 0) +
      (if S.inS (mkV m hm i true true) && S.inS (mkV m hm (i + 1) true false) then 1 else 0) +
      (if S.inS (mkV m hm i true true) && S.inS (mkV m hm (i + 1) true true) then 1 else 0) +
      (if S.inS (mkV m hm (i + m - 1) false true) && S.inS (mkV m hm i true true) then 1 else 0) +
      (if S.inS (mkV m hm (i + m - 1) true true) && S.inS (mkV m hm i true true) then 1 else 0) := by
    simpa using h11
  have hsum :
      (if S.inS (mkV m hm i false false) then (if i % m = 0 then 1 else 2) else 0) +
      (if S.inS (mkV m hm i false true)  then 2 else 0) +
      (if S.inS (mkV m hm i true false)  then 2 else 0) +
      (if S.inS (mkV m hm i true true)   then (if i % m = 0 then 1 else 2) else 0) =
      S.cCnt (i + m - 1) + S.cCnt i + 2 * S.mCnt i := by
    rw [h00', h01', h10', h11']
    simp only [InducedSub.cCnt, InducedSub.hCnt, InducedSub.mCnt, hmk_step]
    omega
  by_cases hi0 : i % m = 0
  · have hm00 : mkV m hm i false false = mkV m hm 0 false false :=
      (mkV_eq_iff hm _ _ _ _ _ _).mpr ⟨by simp [hi0], rfl, rfl⟩
    have hm11 : mkV m hm i true true = mkV m hm 0 true true :=
      (mkV_eq_iff hm _ _ _ _ _ _).mpr ⟨by simp [hi0], rfl, rfl⟩
    rw [hm00, hin00, hm11, hin11] at hsum
    simp only [hi0, ↓reduceIte, InducedSub.bCnt, hm00, hin00, hm11, hin11] at hsum ⊢
    cases h01 : S.inS (mkV m hm i false true) <;> cases h10 : S.inS (mkV m hm i true false) <;>
    simp [h01, h10] at hsum ⊢ <;> omega
  · simp only [hi0, ↓reduceIte, InducedSub.bCnt] at hsum ⊢
    cases h00c : S.inS (mkV m hm i false false) <;> cases h01c : S.inS (mkV m hm i false true) <;>
    cases h10c : S.inS (mkV m hm i true false) <;> cases h11c : S.inS (mkV m hm i true true) <;>
    simp [h00c, h01c, h10c, h11c] at hsum ⊢ <;> omega

/-- Path edge count identity: `∑ cCnt + ∑ mCnt = k - 1`. -/
private theorem sum_cCnt_add_mCnt_path {m k : Nat} {hm : m ≥ 3}
    (S : InducedSub m k hm false)
    (h0 : S.f ⟨0, by have := S.hk; omega⟩ = mkV m hm 0 false false)
    (hl : S.f ⟨k - 1, by have := S.hk; omega⟩ = mkV m hm 0 true true) :
    sumRange m S.cCnt + sumRange m S.mCnt = k - 1 := by
  have hsum : sumRange m (fun i => 2 * S.bCnt i) =
              sumRange m (fun i => S.cCnt (i + m - 1) + S.cCnt i + 2 * S.mCnt i + (if i % m = 0 then 2 else 0)) :=
    sumRange_congr fun i _ => block_handshake_path S h0 hl i
  rw [sumRange_mul_left, S.sum_bCnt_eq_k, sumRange_add, sumRange_add, sumRange_add,
      sumRange_mul_left] at hsum
  have hshift : sumRange m (fun i => S.cCnt (i + m - 1)) = sumRange m S.cCnt := by
    have := sumRange_shift_mod m (by omega) S.cCnt
    have h1 : sumRange m (fun i => S.cCnt ((i + m - 1) % m)) =
              sumRange m (fun i => S.cCnt (i + m - 1)) := sumRange_congr fun i _ => S.cCnt_mod _
    have h2 : sumRange m (fun i => S.cCnt (i % m)) = sumRange m S.cCnt := sumRange_congr fun i _ => S.cCnt_mod _
    rw [h1, h2] at this; exact this
  have hsingle : sumRange m (fun i => if i % m = 0 then 2 else 0) = 2 := by
    rw [sumRange_single (by omega : 0 < m) (fun i hi hne => by rw [Nat.mod_eq_of_lt hi, if_neg hne]),
        Nat.zero_mod, if_pos rfl]
  rw [hshift, hsingle] at hsum
  omega

/-- No `mCnt i = 2` for `i % m ≠ 0` in any induced path of length `≥ 7` between `0^{00}` and `0^{11}`. -/
private theorem mCnt_le_one_of_ne_zero {m k : Nat} {hm : m ≥ 3} (hk7 : k ≥ 7)
    (S : InducedSub m k hm false)
    (h0 : S.f ⟨0, by have := S.hk; omega⟩ = mkV m hm 0 false false)
    (hl : S.f ⟨k - 1, by have := S.hk; omega⟩ = mkV m hm 0 true true)
    (i : Nat) (hi : i % m ≠ 0) : S.mCnt i ≤ 1 := by
  by_cases h2 : S.mCnt i = 2
  · exfalso
    unfold InducedSub.mCnt at h2
    have h00 : S.inS (mkV m hm i false false) = true := by
      cases hA : S.inS (mkV m hm i false false) <;> cases hB : S.inS (mkV m hm i false true) <;>
      cases hC : S.inS (mkV m hm i true false) <;> cases hD : S.inS (mkV m hm i true true) <;>
      simp [hA, hB, hC, hD] at h2 ⊢
    have h01 : S.inS (mkV m hm i false true) = true := by
      cases hA : S.inS (mkV m hm i false false) <;> cases hB : S.inS (mkV m hm i false true) <;>
      cases hC : S.inS (mkV m hm i true false) <;> cases hD : S.inS (mkV m hm i true true) <;>
      simp [hA, hB, hC, hD] at h2 ⊢
    have h10 : S.inS (mkV m hm i true false) = true := by
      cases hA : S.inS (mkV m hm i false false) <;> cases hB : S.inS (mkV m hm i false true) <;>
      cases hC : S.inS (mkV m hm i true false) <;> cases hD : S.inS (mkV m hm i true true) <;>
      simp [hA, hB, hC, hD] at h2 ⊢
    have h11 : S.inS (mkV m hm i true true) = true := by
      cases hA : S.inS (mkV m hm i false false) <;> cases hB : S.inS (mkV m hm i false true) <;>
      cases hC : S.inS (mkV m hm i true false) <;> cases hD : S.inS (mkV m hm i true true) <;>
      simp [hA, hB, hC, hD] at h2 ⊢
    have hno_prev : ∀ c a : Bool, S.inS (mkV m hm (i + m - 1) c a) = false := fun c a => by
      cases a
      · exact S.match_blocks_prev i false h00 h01 c
      · exact S.match_blocks_prev i true h10 h11 c
    have hex_next : ∀ b : Bool,
        S.inS (mkV m hm (i + 1) b false) = true ∨ S.inS (mkV m hm (i + 1) b true) = true := by
      intro b
      have hu : S.inS (mkV m hm i false b) = true := by cases b <;> assumption
      have h := deg_mkV_path S h0 hl i false b hu
      rw [if_neg (show ¬ (i % m = 0 ∧ _) from fun hc => hi hc.1), hno_prev false false, hno_prev true false] at h
      cases hf : S.inS (mkV m hm (i + 1) b false) <;> cases ht : S.inS (mkV m hm (i + 1) b true)
      · rw [hf, ht] at h; cases b <;> simp [h00, h01] at h
      · right; rfl
      · left; rfl
      · left; rfl
    rcases hex_next false with hd0 | hd0 <;> rcases hex_next true with hd1 | hd1
    all_goals
      have hne_i : i % m ≠ (i + 1) % m := by
        intro h
        exact (nextI_ne_self hm ⟨i % m, Nat.mod_lt _ (by omega)⟩)
          (Fin.ext (by simp only [nextI, Nat.mod_add_mod]; exact h.symm))
      exact S.no_c6_inS hk7 h00 hd0 h10 h11 hd1 h01
        ((adj_mkV_iff hm _ _ _ _ _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        ((adj_mkV_iff hm _ _ _ _ _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
        ((adj_mkV_iff hm _ _ _ _ _ _).mpr (Or.inl ⟨rfl, rfl, rfl⟩))
        ((adj_mkV_iff hm _ _ _ _ _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        ((adj_mkV_iff hm _ _ _ _ _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
        ((adj_mkV_iff hm _ _ _ _ _ _).mpr (Or.inl ⟨rfl, rfl, rfl⟩))
        (fun h => Bool.false_ne_true ((mkV_eq_iff hm _ _ _ _ _ _).mp h).2.1)
        (fun h => hne_i ((mkV_eq_iff hm _ _ _ _ _ _).mp h).1.symm)
        (fun h => hne_i ((mkV_eq_iff hm _ _ _ _ _ _).mp h).1)
        (fun h => Bool.false_ne_true ((mkV_eq_iff hm _ _ _ _ _ _).mp h).2.1.symm)
        (fun h => hne_i ((mkV_eq_iff hm _ _ _ _ _ _).mp h).1.symm)
        (fun h => hne_i ((mkV_eq_iff hm _ _ _ _ _ _).mp h).1)
  · have : S.mCnt i ≤ 2 := by unfold InducedSub.mCnt; split <;> split <;> omega
    omega

/-- In any induced path between `0^{00}` and `0^{11}`, `mCnt i ≥ 1` (`i % m ≠ 0`) implies `cCnt i ≥ 2`. -/
private theorem cCnt_ge_two_of_mCnt_pos_path {m k : Nat} {hm : m ≥ 3}
    (S : InducedSub m k hm false)
    (h0 : S.f ⟨0, by have := S.hk; omega⟩ = mkV m hm 0 false false)
    (hl : S.f ⟨k - 1, by have := S.hk; omega⟩ = mkV m hm 0 true true)
    (i : Nat) (hi : i % m ≠ 0) (hm1 : 1 ≤ S.mCnt i) : 2 ≤ S.cCnt i := by
  have ha_ex : ∃ a : Bool, S.inS (mkV m hm i a false) = true ∧ S.inS (mkV m hm i a true) = true := by
    unfold InducedSub.mCnt at hm1
    cases hA : S.inS (mkV m hm i false false) <;> cases hB : S.inS (mkV m hm i false true) <;>
    cases hC : S.inS (mkV m hm i true false) <;> cases hD : S.inS (mkV m hm i true true) <;>
    simp [hA, hB, hC, hD] at hm1 ⊢
  rcases ha_ex with ⟨a, h_0, h_1⟩
  have hno0 := S.match_blocks_prev i a h_0 h_1 false
  have hno1 := S.match_blocks_prev i a h_0 h_1 true
  have hdeg_ex : ∀ b : Bool,
      S.inS (mkV m hm (i + 1) b false) = true ∨ S.inS (mkV m hm (i + 1) b true) = true := by
    intro b
    have hu : S.inS (mkV m hm i a b) = true := by cases b <;> assumption
    have h := deg_mkV_path S h0 hl i a b hu
    rw [if_neg (show ¬ (i % m = 0 ∧ _) from fun hc => hi hc.1), hno0, hno1] at h
    cases hf : S.inS (mkV m hm (i + 1) b false) <;> cases ht : S.inS (mkV m hm (i + 1) b true)
    · rw [hf, ht] at h; cases b <;> simp [h_0, h_1] at h
    · right; rfl
    · left; rfl
    · left; rfl
  have hh0 : 1 ≤ S.hCnt i false := by
    rcases hdeg_ex false with hf | ht
    · unfold InducedSub.hCnt; cases a <;> simp [h_0, hf] <;> omega
    · unfold InducedSub.hCnt; cases a <;> simp [h_0, ht] <;> omega
  have hh1 : 1 ≤ S.hCnt i true := by
    rcases hdeg_ex true with hf | ht
    · unfold InducedSub.hCnt; cases a <;> simp [h_1, hf] <;> omega
    · unfold InducedSub.hCnt; cases a <;> simp [h_1, ht] <;> omega
  unfold InducedSub.cCnt; omega

/-- Helper: two vertices `S.f p` and `S.f q` with `p.val + 1 = q.val` are adjacent in `Gm m`,
    hence their block indices differ by at most `1` mod `m`. -/
private theorem path_step_adj {m k : Nat} {hm : m ≥ 3} (S : InducedSub m k hm false)
    (p q : Fin k) (hpq : p.val + 1 = q.val ∨ q.val + 1 = p.val) :
    (Gm m hm).adj (S.f p) (S.f q) := by
  have := (S.adj_iff p q).mpr
  simp only [Bool.false_eq_true, ↓reduceIte, SimpleGraph.pathAdj] at this
  exact this hpq

/-- Helper: if `S.cCnt j = 0`, no step of the path can cross between block `j` and block `j + 1`. -/
private theorem no_cross_of_cCnt_zero {m k : Nat} {hm : m ≥ 3} (S : InducedSub m k hm false)
    (j : Nat) (hcz : S.cCnt j = 0) (p q : Fin k) (hpq : p.val + 1 = q.val ∨ q.val + 1 = p.val)
    (hp : (S.f p).1.val = j % m) (hq : (S.f q).1.val = (j + 1) % m) : False := by
  have hadj := path_step_adj S p q hpq
  rcases hfp : S.f p with ⟨ip, ap, bp⟩
  rcases hfq : S.f q with ⟨iq, aq, bq⟩
  rw [hfp] at hp; rw [hfq] at hq
  dsimp only at hp hq
  rw [hfp, hfq] at hadj
  have hmp : (ip, ap, bp) = mkV m hm j ap bp := (by simp [mkV, Prod.mk.injEq, Fin.ext_iff, hp])
  have hmq : (iq, aq, bq) = mkV m hm (j + 1) aq bq := (by simp [mkV, Prod.mk.injEq, Fin.ext_iff, hq])
  have hp_in : S.inS (mkV m hm j ap bp) = true := (S.inS_iff _).mpr ⟨p, hfp.trans hmp⟩
  have hq_in : S.inS (mkV m hm (j + 1) aq bq) = true := (S.inS_iff _).mpr ⟨q, hfq.trans hmq⟩
  rw [hmp, hmq, adj_mkV_iff hm] at hadj
  have hne : j % m ≠ (j + 1) % m := fun h =>
    (nextI_ne_self hm ⟨j % m, Nat.mod_lt _ (by omega)⟩)
      (Fin.ext (by simp only [nextI, Nat.mod_add_mod]; exact h.symm))
  have hne2 : (j + 1 + 1) % m ≠ j % m := fun h => by
    apply nextI_ne_prevI hm ⟨(j + 1) % m, Nat.mod_lt _ (by omega)⟩
    apply Fin.ext
    have hsub : ((j + 1) % m + m - 1) % m = j % m := by
      have hj1 := Nat.mod_lt (j + 1) (show 0 < m by omega)
      have hdm : j + 1 = ((j + 1) / m) * m + (j + 1) % m := by
        rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
      have heq : j + m = ((j + 1) % m + m - 1) + ((j + 1) / m) * m := by omega
      have := congrArg (· % m) heq
      rw [Nat.add_mod_right, Nat.add_mul_mod_self_right] at this
      exact this.symm
    simp only [nextI, prevI, Nat.mod_add_mod, hsub]
    exact h
  rcases hadj with ⟨he, _, _⟩ | ⟨_, hb⟩ | ⟨he, _⟩
  · exact hne he.symm
  · subst hb
    have hge : 1 ≤ S.cCnt j := by
      unfold InducedSub.cCnt InducedSub.hCnt
      cases ap <;> cases bp <;> cases bq <;> simp_all <;> omega
    omega
  · exact hne2 he.symm

/-- Local lemma: `3 * countRange` upper bound for a `gap ≥ 3` set contained in `[lo, hi]`
    with `lo ≥ 1, hi ≤ m - 2` (non-wrapping). -/
private theorem three_mul_countRange_le_range {m : Nat} (p : Nat → Bool)
    (lo len : Nat)
    (hgap1 : ∀ i, lo ≤ i → i + 1 < lo + len → p i = true → p (i + 1) = false)
    (hgap2 : ∀ i, lo ≤ i → i + 2 < lo + len → p i = true → p (i + 2) = false) :
    3 * sumRange len (fun j => if p (lo + j) then 1 else 0) ≤ len + 2 := by
  have hshift1 : ∀ a k, sumRange (k + 1) (fun j => if p (a + j) then 1 else 0) =
      (if p a then 1 else 0) + sumRange k (fun j => if p (a + 1 + j) then 1 else 0) := by
    intro a k; induction k with
    | zero => simp [sumRange]
    | succ k ihk =>
      change sumRange (k + 1) (fun j => if p (a + j) then 1 else 0) + (if p (a + (k + 1)) then 1 else 0) =
             (if p a then 1 else 0) + (sumRange k (fun j => if p (a + 1 + j) then 1 else 0) + (if p (a + 1 + k) then 1 else 0))
      rw [ihk, show a + (k + 1) = a + 1 + k by omega]; omega
  -- Strong induction on `len`
  have aux : ∀ n, ∀ lo',
      (∀ i, lo' ≤ i → i + 1 < lo' + n → p i = true → p (i + 1) = false) →
      (∀ i, lo' ≤ i → i + 2 < lo' + n → p i = true → p (i + 2) = false) →
      3 * sumRange n (fun j => if p (lo' + j) then 1 else 0) ≤ n + 2 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro lo' g1 g2
      match n with
      | 0 => simp [sumRange]
      | 1 => simp [sumRange]; split <;> omega
      | 2 =>
        cases h0 : p lo'
        · rw [hshift1, h0]; simp [sumRange]; split <;> omega
        · have h1 := g1 lo' (by omega) (by omega) h0
          simp [sumRange, h0, h1]
      | n + 3 =>
        cases h0 : p lo'
        · rw [hshift1, h0]
          have := ih (n + 2) (by omega) (lo' + 1)
            (fun i h1 h2 => g1 i (by omega) (by omega))
            (fun i h1 h2 => g2 i (by omega) (by omega))
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at *; omega
        · have h1 := g1 lo' (by omega) (by omega) h0
          have h2 := g2 lo' (by omega) (by omega) h0
          rw [hshift1 lo' (n + 2), hshift1 (lo' + 1) (n + 1), hshift1 (lo' + 2) n]
          have h3 : (if p (lo' + 1) then 1 else 0) = 0 := by
            rw [show lo' + 1 = lo' + 1 from rfl, h1]; rfl
          have h4 : (if p (lo' + 2) then 1 else 0) = 0 := by
            rw [show lo' + 1 + 1 = lo' + 2 by omega, h2]; rfl
          have := ih n (by omega) (lo' + 3)
            (fun i ha hb => g1 i (by omega) (by omega))
            (fun i ha hb => g2 i (by omega) (by omega))
          have hsum_eq : sumRange n (fun j => if p (lo' + 1 + 1 + 1 + j) then 1 else 0) =
                         sumRange n (fun j => if p (lo' + 3 + j) then 1 else 0) :=
            sumRange_congr fun j _ => by rw [show lo' + 1 + 1 + 1 + j = lo' + 3 + j by omega]
          rw [h0, hsum_eq]; simp only [↓reduceIte]
          rw [show lo' + 1 + 1 = lo' + 2 by omega, h1, h2]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  exact aux len lo hgap1 hgap2

/-- Helper: `f p` in `B_i` implies `(f (p+1))` is in `B_{i-1}, B_i, B_{i+1}`. -/
private theorem step_block_adj {m k : Nat} {hm : m ≥ 3} (S : InducedSub m k hm false)
    (p q : Fin k) (hpq : p.val + 1 = q.val ∨ q.val + 1 = p.val) :
    (S.f q).1.val = (S.f p).1.val ∨
    (S.f q).1.val = ((S.f p).1.val + 1) % m ∨
    ((S.f q).1.val + 1) % m = (S.f p).1.val := by
  have hadj := path_step_adj S p q hpq
  rcases hfp : S.f p with ⟨ip, ap, bp⟩
  rcases hfq : S.f q with ⟨iq, aq, bq⟩
  rw [hfp, hfq] at hadj
  have e1 : (ip, ap, bp) = mkV m hm ip.val ap bp := by simp [mkV, Prod.mk.injEq, Fin.ext_iff, Nat.mod_eq_of_lt ip.isLt]
  have e2 : (iq, aq, bq) = mkV m hm iq.val aq bq := by simp [mkV, Prod.mk.injEq, Fin.ext_iff, Nat.mod_eq_of_lt iq.isLt]
  rw [e1, e2, adj_mkV_lt_iff hm ip.isLt iq.isLt] at hadj
  dsimp only
  rcases hadj with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · left; exact h
  · right; left; exact h
  · right; right; exact h.symm

/-- Helper: trapped walk — if `A : Nat → Bool` is a subset of blocks such that `A 0 = false`,
    some `p0 : Fin k` has `A (S.f p0).1.val = true`, and no path edge leaves `A` except via `p0`,
    AND some `q` adjacent to `p0` (`q = p0 + 1` or `q = p0 - 1`) lies in `A`, contradiction! -/
private theorem trapped_walk_false {m k : Nat} {hm : m ≥ 3} (S : InducedSub m k hm false)
    (h0 : S.f ⟨0, by have := S.hk; omega⟩ = mkV m hm 0 false false)
    (hl : S.f ⟨k - 1, by have := S.hk; omega⟩ = mkV m hm 0 true true)
    (A : Nat → Bool) (hA0 : A 0 = false)
    (p0 : Fin k) (hp0_ne0 : p0.val ≠ 0) (hp0_nel : p0.val ≠ k - 1)
    (hexit : ∀ (p q : Fin k), (p.val + 1 = q.val ∨ q.val + 1 = p.val) →
      A (S.f p).1.val = true → A (S.f q).1.val = false → q = p0)
    (hin_next : A (S.f ⟨p0.val + 1, by have := S.hk; omega⟩).1.val = true) : False := by
  have hk := S.hk
  have hp0 := p0.isLt
  have hall : ∀ d (hd : p0.val + 1 + d < k), A (S.f ⟨p0.val + 1 + d, hd⟩).1.val = true := by
    intro d
    induction d with
    | zero => intro _; exact hin_next
    | succ d ih =>
      intro hlt
      have hprev := ih (by omega)
      cases hc : A (S.f ⟨p0.val + 1 + (d + 1), hlt⟩).1.val
      · have heq := hexit ⟨p0.val + 1 + d, by omega⟩ ⟨p0.val + 1 + (d + 1), hlt⟩
          (Or.inl rfl) hprev hc
        have := congrArg Fin.val heq; dsimp only at this; omega
      · rfl
  have hlast := hall (k - 1 - (p0.val + 1)) (by omega)
  have hlast_eq : (⟨p0.val + 1 + (k - 1 - (p0.val + 1)), by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [hlast_eq, hl] at hlast
  simp [mkV, hA0] at hlast

/-- Lemma 4.2: For every `t ≥ 4` and `3 ≤ m ≤ t - 1`, `Gm m` fails `C_{2t}`-addition-saturation
    on the non-edge `0^{00} → 0^{11}`. -/
theorem not_addSat_of_lt_t {t m : Nat} (ht : t ≥ 4) (hm3 : m ≥ 3) (hlt : m ≤ t - 1) :
    ¬ ((Gm m hm3).addEdge (mkV m hm3 0 false false) (mkV m hm3 0 true true)).HasInducedCycle (2 * t) := by
  intro hcyc
  have hne : mkV m hm3 0 false false ≠ mkV m hm3 0 true true :=
    fun h => Bool.false_ne_true ((mkV_eq_iff hm3 _ _ _ _ _ _).mp h).2.1
  have hnad : ¬ (Gm m hm3).adj (mkV m hm3 0 false false) (mkV m hm3 0 true true) := by
    rw [adj_mkV_iff hm3]; simp only [Nat.zero_mod]
    rintro (⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
    · exact Bool.false_ne_true h.symm
    · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  -- Extract induced path `P_{2t}` between `0^{00}` and `0^{11}`
  have hex_path : ∃ f : Fin (2 * t) → GmV m,
      f ⟨0, by omega⟩ = mkV m hm3 0 false false ∧
      f ⟨2 * t - 1, by omega⟩ = mkV m hm3 0 true true ∧
      Function.Injective f ∧
      ∀ i j : Fin (2 * t), (Gm m hm3).adj (f i) (f j) ↔ SimpleGraph.pathAdj i j := by
    rcases hcyc with ⟨g, _, hginj, hgadj⟩
    -- Find `pu, pv` such that `g pu = 0^{00}`, `g pv = 0^{11}`, and they are cycle-adjacent
    have hpu_pv : ∃ pu pv : Fin (2 * t),
        g pu = mkV m hm3 0 false false ∧ g pv = mkV m hm3 0 true true ∧
        SimpleGraph.cycAdj (2 * t) pu pv := by
      have h_no_all : ¬ ∀ i j : Fin (2 * t), (Gm m hm3).adj (g i) (g j) ↔ SimpleGraph.cycAdj (2 * t) i j := by
        intro hall
        have hcond := hasInducedCycle_implies_cond hm3 ht ⟨g, by omega, hginj, hall⟩
        omega
      exact Classical.byContradiction fun hnone => by
        apply h_no_all; intro i j
        have := hgadj i j
        unfold SimpleGraph.addEdge at this
        constructor
        · intro ha; exact this.mp (Or.inl ha)
        · intro hc
          rcases this.mpr hc with ha | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · exact ha
          · exact (hnone ⟨i, j, h1, h2, hc⟩).elim
          · exact (hnone ⟨j, i, h2, h1, SimpleGraph.cycAdj_symm hc⟩).elim
    -- Wait: we only need `not_free`? No, for `m ≤ t - 1`, `Gm m` IS `C_{2t}`-free! So `h_no_all` holds!
    rcases hpu_pv with ⟨pu, pv, hgu, hgv, hcy_uv⟩
    -- Orient the cycle so `f 0 = g pu`, `f (2t - 1) = g pv`
    let f : Fin (2 * t) → GmV m :=
      if pv.val = (pu.val + 1) % (2 * t) then
        fun p => g ⟨(pu.val + 2 * t - p.val) % (2 * t), Nat.mod_lt _ (by omega)⟩
      else
        fun p => g ⟨(pu.val + p.val) % (2 * t), Nat.mod_lt _ (by omega)⟩
    refine ⟨f, ?_, ?_, ?_, ?_⟩
    · dsimp only [f]; split
      · simp [Nat.add_mod_right, Nat.mod_eq_of_lt pu.isLt, hgu]
      · simp [Nat.mod_eq_of_lt pu.isLt, hgu]
    · dsimp only [f]; split
      · rename_i hfwd
        have : (pu.val + 2 * t - (2 * t - 1)) % (2 * t) = pv.val := by
          rw [show pu.val + 2 * t - (2 * t - 1) = pu.val + 1 by omega, hfwd]
        simp [this, hgv]
      · rename_i hnfwd
        have hbwd : (pv.val + 1) % (2 * t) = pu.val := hcy_uv.resolve_left (fun h => hnfwd h.symm)
        have : (pu.val + (2 * t - 1)) % (2 * t) = pv.val := by
          have hpv := pv.isLt
          by_cases hlt' : pv.val + 1 < 2 * t
          · rw [Nat.mod_eq_of_lt hlt'] at hbwd
            rw [show pu.val + (2 * t - 1) = pv.val + 2 * t by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hpv]
          · rw [show pv.val + 1 = 2 * t by omega, Nat.mod_self] at hbwd
            rw [← hbwd, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        simp [this, hgv]
    · intro i j heq
      have hmod_inj : ∀ x y : Nat, x < 2 * t → y < 2 * t →
          (pu.val + x) % (2 * t) = (pu.val + y) % (2 * t) → x = y := by
        intro x y hx hy he
        have hpu := pu.isLt
        by_cases h1 : pu.val + x < 2 * t <;> by_cases h2 : pu.val + y < 2 * t
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at he; omega
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at he; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at he; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at he; omega
      have hsub_inj : ∀ x y : Nat, x < 2 * t → y < 2 * t →
          (pu.val + 2 * t - x) % (2 * t) = (pu.val + 2 * t - y) % (2 * t) → x = y := by
        intro x y hx hy he
        have hpu := pu.isLt
        by_cases h1 : pu.val + 2 * t - x < 2 * t <;> by_cases h2 : pu.val + 2 * t - y < 2 * t
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at he; omega
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at he; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at he; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at he; omega
      dsimp only [f] at heq; split at heq
      · have h := congrArg Fin.val (hginj _ _ heq); dsimp at h
        exact Fin.ext (hsub_inj i.val j.val i.isLt j.isLt h)
      · have h := congrArg Fin.val (hginj _ _ heq); dsimp at h
        exact Fin.ext (hmod_inj i.val j.val i.isLt j.isLt h)
    · intro i j
      -- Adjacency between `f i` and `f j` matches `pathAdj` because `addEdge` adds only `{0, 2t-1}`
      have h_cyc_map : SimpleGraph.cycAdj (2 * t) i j ↔ SimpleGraph.pathAdj i j ∨
          (i.val = 0 ∧ j.val = 2 * t - 1) ∨ (i.val = 2 * t - 1 ∧ j.val = 0) := by
        rw [← SimpleGraph.pathAdj_or_ends_iff_cycAdj (by omega) i j]
      dsimp only [f]; split
      · rename_i hfwd
        let φ : Fin (2 * t) → Fin (2 * t) := fun p => ⟨(pu.val + 2 * t - p.val) % (2 * t), Nat.mod_lt _ (by omega)⟩
        have hadj_g := hgadj (φ i) (φ j)
        have h_cyc_eq : SimpleGraph.cycAdj (2 * t) (φ i) (φ j) ↔ SimpleGraph.cycAdj (2 * t) i j := by
          unfold SimpleGraph.cycAdj φ
          have hstep : ∀ a b : Fin (2 * t),
              (((pu.val + 2 * t - a.val) % (2 * t) + 1) % (2 * t) = (pu.val + 2 * t - b.val) % (2 * t)) ↔
              ((b.val + 1) % (2 * t) = a.val) := by
            intro a b; have ha := a.isLt; have hb := b.isLt; have hpu := pu.isLt
            rw [Nat.mod_add_mod]
            have hA : (pu.val + 2 * t - a.val + 1) % (2 * t) =
                if a.val = 0 then (pu.val + 1) % (2 * t)
                else if pu.val + 1 < a.val then pu.val + 1 + 2 * t - a.val
                else pu.val + 1 - a.val := by
              by_cases h0' : a.val = 0
              · rw [if_pos h0', h0', Nat.sub_zero, show pu.val + 2 * t + 1 = (pu.val + 1) + 2 * t by omega,
                    Nat.add_mod_right]
              · rw [if_neg h0']
                by_cases h1' : pu.val + 1 < a.val
                · rw [if_pos h1', show pu.val + 2 * t - a.val + 1 = pu.val + 1 + 2 * t - a.val by omega,
                      Nat.mod_eq_of_lt (by omega)]
                · rw [if_neg h1', show pu.val + 2 * t - a.val + 1 = (pu.val + 1 - a.val) + 2 * t by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hB : (pu.val + 2 * t - b.val) % (2 * t) =
                if pu.val < b.val then pu.val + 2 * t - b.val else pu.val - b.val := by
              by_cases h1' : pu.val < b.val
              · rw [if_pos h1', Nat.mod_eq_of_lt (by omega)]
              · rw [if_neg h1', show pu.val + 2 * t - b.val = (pu.val - b.val) + 2 * t by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hC : (pu.val + 1) % (2 * t) = if pu.val + 1 < 2 * t then pu.val + 1 else 0 := by
              by_cases h1' : pu.val + 1 < 2 * t
              · rw [if_pos h1', Nat.mod_eq_of_lt h1']
              · rw [if_neg h1', show pu.val + 1 = 2 * t by omega, Nat.mod_self]
            have hD : (b.val + 1) % (2 * t) = if b.val + 1 < 2 * t then b.val + 1 else 0 := by
              by_cases h1' : b.val + 1 < 2 * t
              · rw [if_pos h1', Nat.mod_eq_of_lt h1']
              · rw [if_neg h1', show b.val + 1 = 2 * t by omega, Nat.mod_self]
            rw [hA, hB, hC, hD]
            by_cases h0' : a.val = 0 <;> by_cases h1' : pu.val + 1 < a.val <;>
            by_cases h2' : pu.val < b.val <;> by_cases h3' : pu.val + 1 < 2 * t <;>
            by_cases h4' : b.val + 1 < 2 * t <;> simp [h0', h1', h2', h3', h4'] <;> omega
          rw [hstep i j, hstep j i]; exact Or.comm
        have hφ0 : g (φ ⟨0, by omega⟩) = mkV m hm3 0 false false := by
          simp [φ, Nat.add_mod_right, Nat.mod_eq_of_lt pu.isLt, hgu]
        have hφl : g (φ ⟨2 * t - 1, by omega⟩) = mkV m hm3 0 true true := by
          have : (pu.val + 2 * t - (2 * t - 1)) % (2 * t) = pv.val := by
            rw [show pu.val + 2 * t - (2 * t - 1) = pu.val + 1 by omega, hfwd]
          simp [φ, this, hgv]
        have h_ends : ((g (φ i) = mkV m hm3 0 false false ∧ g (φ j) = mkV m hm3 0 true true) ∨
                       (g (φ i) = mkV m hm3 0 true true ∧ g (φ j) = mkV m hm3 0 false false)) ↔
                      ((i.val = 0 ∧ j.val = 2 * t - 1) ∨ (i.val = 2 * t - 1 ∧ j.val = 0)) := by
          have hφinj : ∀ a b, g (φ a) = g (φ b) → a = b := fun a b he => by
            have h := congrArg Fin.val (hginj _ _ he); dsimp [φ] at h
            have ha := a.isLt; have hb := b.isLt; have hpu := pu.isLt
            have hred : ∀ x : Nat, x < 4 * t → x % (2 * t) = if x < 2 * t then x else x - 2 * t := fun x hx => by
              by_cases h' : x < 2 * t
              · rw [if_pos h', Nat.mod_eq_of_lt h']
              · rw [if_neg h', Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hred _ (by omega), hred _ (by omega)] at h
            apply Fin.ext; split at h <;> split at h <;> omega
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · left; exact ⟨congrArg Fin.val (hφinj i ⟨0, by omega⟩ (h1.trans hφ0.symm)),
                           congrArg Fin.val (hφinj j ⟨2 * t - 1, by omega⟩ (h2.trans hφl.symm))⟩
            · right; exact ⟨congrArg Fin.val (hφinj i ⟨2 * t - 1, by omega⟩ (h1.trans hφl.symm)),
                            congrArg Fin.val (hφinj j ⟨0, by omega⟩ (h2.trans hφ0.symm))⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · left; exact ⟨by rw [show i = ⟨0, by omega⟩ from Fin.ext h1, hφ0],
                           by rw [show j = ⟨2 * t - 1, by omega⟩ from Fin.ext h2, hφl]⟩
            · right; exact ⟨by rw [show i = ⟨2 * t - 1, by omega⟩ from Fin.ext h1, hφl],
                            by rw [show j = ⟨0, by omega⟩ from Fin.ext h2, hφ0]⟩
        rw [h_cyc_eq, h_cyc_map] at hadj_g
        unfold SimpleGraph.addEdge at hadj_g
        dsimp only at hadj_g
        rw [h_ends] at hadj_g
        constructor
        · intro ha
          rcases hadj_g.mp (Or.inl ha) with hp | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hp
          · exfalso
            change (Gm m hm3).adj (g (φ i)) (g (φ j)) at ha
            rw [show i = ⟨0, by omega⟩ from Fin.ext h1, hφ0,
                show j = ⟨2 * t - 1, by omega⟩ from Fin.ext h2, hφl] at ha
            exact hnad ha
          · exfalso
            change (Gm m hm3).adj (g (φ i)) (g (φ j)) at ha
            rw [show i = ⟨2 * t - 1, by omega⟩ from Fin.ext h1, hφl,
                show j = ⟨0, by omega⟩ from Fin.ext h2, hφ0] at ha
            exact hnad ((Gm m hm3).symm ha)
        · intro hp
          rcases hadj_g.mpr (Or.inl hp) with ha | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · exact ha
          · unfold SimpleGraph.pathAdj at hp; omega
          · unfold SimpleGraph.pathAdj at hp; omega
      · rename_i hnfwd
        let φ : Fin (2 * t) → Fin (2 * t) := fun p => ⟨(pu.val + p.val) % (2 * t), Nat.mod_lt _ (by omega)⟩
        have hbwd : (pv.val + 1) % (2 * t) = pu.val := hcy_uv.resolve_left (fun h => hnfwd h.symm)
        have hadj_g := hgadj (φ i) (φ j)
        have h_cyc_eq : SimpleGraph.cycAdj (2 * t) (φ i) (φ j) ↔ SimpleGraph.cycAdj (2 * t) i j := by
          unfold SimpleGraph.cycAdj φ
          have hstep : ∀ a b : Fin (2 * t),
              (((pu.val + a.val) % (2 * t) + 1) % (2 * t) = (pu.val + b.val) % (2 * t)) ↔
              ((a.val + 1) % (2 * t) = b.val) := by
            intro a b; have ha := a.isLt; have hb := b.isLt; have hpu := pu.isLt
            rw [Nat.mod_add_mod]
            have hA : (pu.val + a.val + 1) % (2 * t) =
                if a.val + 1 = 2 * t then pu.val
                else if pu.val + a.val + 1 < 2 * t then pu.val + a.val + 1
                else pu.val + a.val + 1 - 2 * t := by
              by_cases h0' : a.val + 1 = 2 * t
              · rw [if_pos h0', show pu.val + a.val + 1 = pu.val + 2 * t by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt hpu]
              · rw [if_neg h0']
                by_cases h1' : pu.val + a.val + 1 < 2 * t
                · rw [if_pos h1', Nat.mod_eq_of_lt h1']
                · rw [if_neg h1', Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            have hB : (pu.val + b.val) % (2 * t) =
                if pu.val + b.val < 2 * t then pu.val + b.val else pu.val + b.val - 2 * t := by
              by_cases h1' : pu.val + b.val < 2 * t
              · rw [if_pos h1', Nat.mod_eq_of_lt h1']
              · rw [if_neg h1', Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            have hC : (a.val + 1) % (2 * t) = if a.val + 1 = 2 * t then 0 else a.val + 1 := by
              by_cases h1' : a.val + 1 = 2 * t
              · rw [if_pos h1', h1', Nat.mod_self]
              · rw [if_neg h1', Nat.mod_eq_of_lt (by omega)]
            rw [hA, hB, hC]
            by_cases h0' : a.val + 1 = 2 * t <;> by_cases h1' : pu.val + a.val + 1 < 2 * t <;>
            by_cases h2' : pu.val + b.val < 2 * t <;> simp [h0', h1', h2'] <;> omega
          rw [hstep i j, hstep j i]
        have hφ0 : g (φ ⟨0, by omega⟩) = mkV m hm3 0 false false := by
          simp [φ, Nat.mod_eq_of_lt pu.isLt, hgu]
        have hφl : g (φ ⟨2 * t - 1, by omega⟩) = mkV m hm3 0 true true := by
          have : (pu.val + (2 * t - 1)) % (2 * t) = pv.val := by
            have hpv := pv.isLt
            by_cases hlt' : pv.val + 1 < 2 * t
            · rw [Nat.mod_eq_of_lt hlt'] at hbwd
              rw [show pu.val + (2 * t - 1) = pv.val + 2 * t by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hpv]
            · rw [show pv.val + 1 = 2 * t by omega, Nat.mod_self] at hbwd
              rw [← hbwd, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
          simp [φ, this, hgv]
        have h_ends : ((g (φ i) = mkV m hm3 0 false false ∧ g (φ j) = mkV m hm3 0 true true) ∨
                       (g (φ i) = mkV m hm3 0 true true ∧ g (φ j) = mkV m hm3 0 false false)) ↔
                      ((i.val = 0 ∧ j.val = 2 * t - 1) ∨ (i.val = 2 * t - 1 ∧ j.val = 0)) := by
          have hφinj : ∀ a b, g (φ a) = g (φ b) → a = b := fun a b he => by
            have h := congrArg Fin.val (hginj _ _ he); dsimp [φ] at h
            have ha := a.isLt; have hb := b.isLt; have hpu := pu.isLt
            have hred : ∀ x : Nat, x < 4 * t → x % (2 * t) = if x < 2 * t then x else x - 2 * t := fun x hx => by
              by_cases h' : x < 2 * t
              · rw [if_pos h', Nat.mod_eq_of_lt h']
              · rw [if_neg h', Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hred _ (by omega), hred _ (by omega)] at h
            apply Fin.ext; split at h <;> split at h <;> omega
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · left; exact ⟨congrArg Fin.val (hφinj i ⟨0, by omega⟩ (h1.trans hφ0.symm)),
                           congrArg Fin.val (hφinj j ⟨2 * t - 1, by omega⟩ (h2.trans hφl.symm))⟩
            · right; exact ⟨congrArg Fin.val (hφinj i ⟨2 * t - 1, by omega⟩ (h1.trans hφl.symm)),
                            congrArg Fin.val (hφinj j ⟨0, by omega⟩ (h2.trans hφ0.symm))⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · left; exact ⟨by rw [show i = ⟨0, by omega⟩ from Fin.ext h1, hφ0],
                           by rw [show j = ⟨2 * t - 1, by omega⟩ from Fin.ext h2, hφl]⟩
            · right; exact ⟨by rw [show i = ⟨2 * t - 1, by omega⟩ from Fin.ext h1, hφl],
                            by rw [show j = ⟨0, by omega⟩ from Fin.ext h2, hφ0]⟩
        rw [h_cyc_eq, h_cyc_map] at hadj_g
        unfold SimpleGraph.addEdge at hadj_g
        dsimp only at hadj_g
        rw [h_ends] at hadj_g
        constructor
        · intro ha
          rcases hadj_g.mp (Or.inl ha) with hp | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hp
          · exfalso
            change (Gm m hm3).adj (g (φ i)) (g (φ j)) at ha
            rw [show i = ⟨0, by omega⟩ from Fin.ext h1, hφ0,
                show j = ⟨2 * t - 1, by omega⟩ from Fin.ext h2, hφl] at ha
            exact hnad ha
          · exfalso
            change (Gm m hm3).adj (g (φ i)) (g (φ j)) at ha
            rw [show i = ⟨2 * t - 1, by omega⟩ from Fin.ext h1, hφl,
                show j = ⟨0, by omega⟩ from Fin.ext h2, hφ0] at ha
            exact hnad ((Gm m hm3).symm ha)
        · intro hp
          rcases hadj_g.mpr (Or.inl hp) with ha | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · exact ha
          · unfold SimpleGraph.pathAdj at hp; omega
          · unfold SimpleGraph.pathAdj at hp; omega
  rcases hex_path with ⟨f, hf0, hfl, hfinj, hfadj⟩
  let S : InducedSub m (2 * t) hm3 false := ⟨f, by omega, hfinj, fun i j => by simpa using hfadj i j⟩
  have hk7 : 2 * t ≥ 7 := by omega
  have htot := sum_cCnt_add_mCnt_path S hf0 hfl
  have hcle := S.cCnt_le_three hk7
  have hmle_nz := mCnt_le_one_of_ne_zero hk7 S hf0 hfl
  have hin00 : S.inS (mkV m hm3 0 false false) = true := (S.inS_iff _).mpr ⟨⟨0, by omega⟩, hf0⟩
  have hin11 : S.inS (mkV m hm3 0 true true) = true := (S.inS_iff _).mpr ⟨⟨2 * t - 1, by omega⟩, hfl⟩
  -- `cCnt (m - 1) + cCnt 0 = 2` always!
  have hc0_sum : S.cCnt (m - 1) + S.cCnt 0 = 2 := by
    have hb0 := block_handshake_path S hf0 hfl 0
    have hprev : S.cCnt (0 + m - 1) = S.cCnt (m - 1) := by congr 1; omega
    rw [hprev] at hb0
    have hrel : S.bCnt 0 = S.mCnt 0 + 2 := by
      unfold InducedSub.bCnt InducedSub.mCnt
      rw [hin00, hin11]
      cases S.inS (mkV m hm3 0 false true) <;> cases S.inS (mkV m hm3 0 true false) <;> simp
    simp only [Nat.zero_mod, ↓reduceIte] at hb0
    omega
  -- All `cCnt i` share the same parity!
  have hpar_step : ∀ i : Nat, S.cCnt (i + 1) % 2 = S.cCnt i % 2 := fun i => by
    have hb := block_handshake_path S hf0 hfl (i + 1)
    have hprev : S.cCnt (i + 1 + m - 1) = S.cCnt i := by
      rw [← S.cCnt_mod (i + 1 + m - 1), show i + 1 + m - 1 = i + m by omega,
          Nat.add_mod_right, S.cCnt_mod]
    rw [hprev] at hb
    by_cases h0' : (i + 1) % m = 0 <;> simp [h0'] at hb <;> omega
  have hpar : ∀ i : Nat, S.cCnt i % 2 = S.cCnt 0 % 2 := fun i => by
    induction i with
    | zero => rfl
    | succ n ih => rw [hpar_step n, ih]
  -- Prove `sumRange m S.cCnt + sumRange m S.mCnt ≤ 2 * m`!
  have hbound : sumRange m S.cCnt + sumRange m S.mCnt ≤ 2 * m := by
    by_cases h_ev : S.cCnt 0 % 2 = 0
    · have heven : ∀ j, S.cCnt j = 0 ∨ S.cCnt j = 2 := fun j => by
        have := hpar j; have := hcle j; omega
      have h0_cases : (S.cCnt 0 = 0 ∧ S.cCnt (m - 1) = 2) ∨ (S.cCnt 0 = 2 ∧ S.cCnt (m - 1) = 0) := by
        rcases heven 0 with h | h <;> rcases heven (m - 1) with h' | h' <;> omega
      rcases h0_cases with ⟨hc0_z, hcl_2⟩ | ⟨hc0_2, hcl_z⟩
      · -- Subcase A1: `cCnt 0 = 0, cCnt (m - 1) = 2`
        have hm0_z : S.mCnt 0 = 0 := by
          have hno01 : S.inS (mkV m hm3 0 false true) = false := by
            cases hc : S.inS (mkV m hm3 0 false true)
            · rfl
            · exfalso
              have hdeg := deg_mkV_path S hf0 hfl 0 false true hc
              simp only [Nat.zero_mod, Bool.false_eq_true, Bool.true_eq_false, and_false, or_self,
                ↓reduceIte, Bool.not_true, hin00] at hdeg
              have hno_p : ∀ c : Bool, S.inS (mkV m hm3 (0 + m - 1) c false) = false := fun c =>
                S.match_blocks_prev 0 false hin00 hc c
              rw [hno_p false, hno_p true] at hdeg
              have h1 : S.inS (mkV m hm3 1 true false) = true ∨ S.inS (mkV m hm3 1 true true) = true := by
                cases hA : S.inS (mkV m hm3 1 true false) <;> cases hB : S.inS (mkV m hm3 1 true true)
                · simp [hA, hB] at hdeg
                · right; rfl
                · left; rfl
                · left; rfl
              have hge : 1 ≤ S.cCnt 0 := by
                rcases h1 with h | h <;> unfold InducedSub.cCnt InducedSub.hCnt <;> simp [hc, h] <;> omega
              omega
          have hno10 : S.inS (mkV m hm3 0 true false) = false := by
            cases hc : S.inS (mkV m hm3 0 true false)
            · rfl
            · exfalso
              have hdeg := deg_mkV_path S hf0 hfl 0 true false hc
              simp only [Nat.zero_mod, Bool.false_eq_true, Bool.true_eq_false, and_false, or_self,
                ↓reduceIte, Bool.not_false, hin11] at hdeg
              have hno_p : ∀ c : Bool, S.inS (mkV m hm3 (0 + m - 1) c true) = false := fun c =>
                S.match_blocks_prev 0 true hc hin11 c
              rw [hno_p false, hno_p true] at hdeg
              have h1 : S.inS (mkV m hm3 1 false false) = true ∨ S.inS (mkV m hm3 1 false true) = true := by
                cases hA : S.inS (mkV m hm3 1 false false) <;> cases hB : S.inS (mkV m hm3 1 false true)
                · simp [hA, hB] at hdeg
                · right; rfl
                · left; rfl
                · left; rfl
              have hge : 1 ≤ S.cCnt 0 := by
                rcases h1 with h | h <;> unfold InducedSub.cCnt InducedSub.hCnt <;> simp [hc, h] <;> omega
              omega
          unfold InducedSub.mCnt; simp [hno01, hno10]
        -- For every `2 ≤ i < m`: `S.cCnt (i - 1) + S.mCnt i ≤ 2`!
        have hpair : ∀ i : Nat, 2 ≤ i → i < m → S.cCnt (i - 1) + S.mCnt i ≤ 2 := fun i hi2 him => by
          have hm1_le := hmle_nz i (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
          rcases heven (i - 1) with hz | h2
          · omega
          · by_cases hmi1 : S.mCnt i = 1
            · exfalso
              have hci2 : S.cCnt i = 2 := by
                have := cCnt_ge_two_of_mCnt_pos_path S hf0 hfl i (by rw [Nat.mod_eq_of_lt (by omega)]; omega) (by omega)
                rcases heven i with hz' | h2' <;> omega
              have hbi3 : S.bCnt i = 3 := by
                have hb := block_handshake_path S hf0 hfl i
                have hprev : S.cCnt (i + m - 1) = S.cCnt (i - 1) := by
                  rw [← S.cCnt_mod (i + m - 1), show i + m - 1 = (i - 1) + m by omega, Nat.add_mod_right, S.cCnt_mod]
                rw [hprev, h2, hci2, hmi1, if_neg (by rw [Nat.mod_eq_of_lt (by omega)]; omega)] at hb
                omega
              -- Find `a` with matching edge in `B_i` and single vertex `w = i^{!a, b}`
              have ha_ex : ∃ a : Bool, S.inS (mkV m hm3 i a false) = true ∧ S.inS (mkV m hm3 i a true) = true ∧
                  ∃ b : Bool, S.inS (mkV m hm3 i (!a) b) = true ∧ S.inS (mkV m hm3 i (!a) (!b)) = false := by
                unfold InducedSub.mCnt at hmi1; unfold InducedSub.bCnt at hbi3
                cases hA : S.inS (mkV m hm3 i false false) <;> cases hB : S.inS (mkV m hm3 i false true) <;>
                cases hC : S.inS (mkV m hm3 i true false) <;> cases hD : S.inS (mkV m hm3 i true true) <;>
                simp [hA, hB, hC, hD] at hmi1 hbi3 ⊢
              rcases ha_ex with ⟨a, hma0, hma1, b, hw_in, hw_out⟩
              have hprev_eq : (i + m - 1) % m = i - 1 := by
                rw [show i + m - 1 = (i - 1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              have hno_prev_a : ∀ c : Bool, S.inS (mkV m hm3 (i - 1) c a) = false := fun c => by
                have hmk_p : mkV m hm3 (i + m - 1) c a = mkV m hm3 (i - 1) c a :=
                  (mkV_eq_iff hm3 _ _ _ _ _ _).mpr ⟨by rw [hprev_eq, Nat.mod_eq_of_lt (by omega)], rfl, rfl⟩
                rw [← hmk_p]
                exact S.match_blocks_prev i a hma0 hma1 c
              have hdeg_next : ∀ x : Bool,
                  S.inS (mkV m hm3 (i + 1) x false) = true ∨ S.inS (mkV m hm3 (i + 1) x true) = true := fun x => by
                have hu : S.inS (mkV m hm3 i a x) = true := by cases x <;> assumption
                have h := deg_mkV_path S hf0 hfl i a x hu
                rw [if_neg (show ¬ (i % m = 0 ∧ _) from fun hc => by rw [Nat.mod_eq_of_lt (by omega)] at hc; omega),
                    S.match_blocks_prev i a hma0 hma1 false,
                    S.match_blocks_prev i a hma0 hma1 true] at h
                cases hf' : S.inS (mkV m hm3 (i + 1) x false) <;> cases ht' : S.inS (mkV m hm3 (i + 1) x true)
                · rw [hf', ht'] at h; cases x <;> simp [hma0, hma1] at h
                · right; rfl
                · left; rfl
                · left; rfl
              have hh_pos : ∀ x : Bool, 1 ≤ S.hCnt i x := fun x => by
                rcases hdeg_next x with hf' | ht'
                · unfold InducedSub.hCnt; cases a <;> cases x <;> simp [hma0, hma1, hf'] <;> omega
                · unfold InducedSub.hCnt; cases a <;> cases x <;> simp [hma0, hma1, ht'] <;> omega
              -- Hence `w = i^{!a, b}` has NO edges to `B_{i+1}`, so BOTH neighbors are `(i-1)^{0,!a}` and `(i-1)^{1,!a}`!
              have hno_w_next : ∀ d : Bool, S.inS (mkV m hm3 (i + 1) b d) = false := fun d => by
                cases hd : S.inS (mkV m hm3 (i + 1) b d)
                · rfl
                · exfalso
                  have hh2 : 2 ≤ S.hCnt i b := by
                    have hma_b : S.inS (mkV m hm3 i a b) = true := by cases b <;> assumption
                    unfold InducedSub.hCnt
                    cases a <;> cases b <;> cases d <;> simp_all <;> omega
                  have := hh_pos (!b); unfold InducedSub.cCnt at hci2
                  cases b <;> simp_all <;> omega
              have hdeg_w := deg_mkV_path S hf0 hfl i (!a) b hw_in
              rw [if_neg (show ¬ (i % m = 0 ∧ _) from fun hc => by rw [Nat.mod_eq_of_lt (by omega)] at hc; omega),
                  hw_out, hno_w_next false, hno_w_next true] at hdeg_w
              have hp0_in : S.inS (mkV m hm3 (i - 1) false (!a)) = true := by
                have hmk_p : ∀ c : Bool, mkV m hm3 (i + m - 1) c (!a) = mkV m hm3 (i - 1) c (!a) := fun c =>
                  (mkV_eq_iff hm3 _ _ _ _ _ _).mpr ⟨by rw [hprev_eq, Nat.mod_eq_of_lt (by omega)], rfl, rfl⟩
                rw [hmk_p false, hmk_p true] at hdeg_w
                cases hA : S.inS (mkV m hm3 (i - 1) false (!a)) <;>
                cases hB : S.inS (mkV m hm3 (i - 1) true (!a)) <;> simp_all
              have hp1_in : S.inS (mkV m hm3 (i - 1) true (!a)) = true := by
                have hmk_p : ∀ c : Bool, mkV m hm3 (i + m - 1) c (!a) = mkV m hm3 (i - 1) c (!a) := fun c =>
                  (mkV_eq_iff hm3 _ _ _ _ _ _).mpr ⟨by rw [hprev_eq, Nat.mod_eq_of_lt (by omega)], rfl, rfl⟩
                rw [hmk_p false, hmk_p true] at hdeg_w
                cases hA : S.inS (mkV m hm3 (i - 1) false (!a)) <;>
                cases hB : S.inS (mkV m hm3 (i - 1) true (!a)) <;> simp_all
              -- Now apply `trapped_walk_false` with `A = {x | 1 ≤ x ∧ x ≤ i - 1}` and `p0` with `f p0 = w`!
              rcases (S.inS_iff _).mp hw_in with ⟨p0, hp0⟩
              have hp0_ne0 : p0.val ≠ 0 := fun h => by
                have heq : mkV m hm3 i (!a) b = mkV m hm3 0 false false := by
                  rw [← hp0, show p0 = ⟨0, by omega⟩ from Fin.ext h]; exact hf0
                have := (mkV_eq_iff hm3 _ _ _ _ _ _).mp heq
                rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at this; omega
              have hp0_nel : p0.val ≠ 2 * t - 1 := fun h => by
                have heq : mkV m hm3 i (!a) b = mkV m hm3 0 true true := by
                  rw [← hp0, show p0 = ⟨2 * t - 1, by omega⟩ from Fin.ext h]; exact hfl
                have := (mkV_eq_iff hm3 _ _ _ _ _ _).mp heq
                rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at this; omega
              let A : Nat → Bool := fun x => decide (1 ≤ x ∧ x ≤ i - 1)
              have hexit : ∀ (p q : Fin (2 * t)), (p.val + 1 = q.val ∨ q.val + 1 = p.val) →
                  A (S.f p).1.val = true → A (S.f q).1.val = false → q = p0 := by
                intro p q hpq hpA hqA
                have hp_b := of_decide_eq_true hpA
                have hq_b := of_decide_eq_false hqA
                rcases step_block_adj S p q hpq with heq | hfwd | hbwd
                · omega
                · by_cases hpi : (S.f p).1.val = i - 1
                  · have hqi : (S.f q).1.val = i := by
                      rw [hpi, show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt (by omega)] at hfwd; exact hfwd
                    have hq_in := (S.inS_iff _).mpr ⟨q, rfl⟩
                    rcases hfq : S.f q with ⟨iq, aq, bq⟩
                    rw [hfq] at hqi hq_in; dsimp only at hqi
                    have hq_mk : (iq, aq, bq) = mkV m hm3 i aq bq :=
                      by simp [mkV, Prod.mk.injEq, Fin.ext_iff, hqi, Nat.mod_eq_of_lt (by omega : i < m)]
                    by_cases haq : aq = !a
                    · by_cases hbq : bq = b
                      · exact S.inj q p0 (by rw [hfq, hp0, hq_mk, haq, hbq])
                      · exfalso
                        have hbq' : bq = !b := by cases bq <;> cases b <;> simp_all
                        rw [hq_mk, haq, hbq', hw_out] at hq_in; exact Bool.false_ne_true hq_in
                    · exfalso
                      have haq' : aq = a := by cases aq <;> cases a <;> simp_all
                      have hadj := path_step_adj S p q hpq
                      rcases hfp : S.f p with ⟨ip, ap, bp⟩
                      rw [hfp] at hpi hadj; dsimp only at hpi; rw [hfq, hq_mk, haq'] at hadj
                      have hp_mk : (ip, ap, bp) = mkV m hm3 (i - 1) ap bp :=
                        by simp [mkV, Prod.mk.injEq, Fin.ext_iff, hpi, Nat.mod_eq_of_lt (by omega : i - 1 < m)]
                      rw [hp_mk, adj_mkV_nat_iff hm3 (by omega) (by omega)] at hadj
                      rcases hadj with ⟨h, _, _⟩ | ⟨_, hbp⟩ | ⟨h, _⟩
                      · omega
                      · have hp_in : S.inS (mkV m hm3 (i - 1) ap a) = true := by
                          rw [← hbp]; exact (S.inS_iff _).mpr ⟨p, hfp.trans hp_mk⟩
                        rw [hno_prev_a ap] at hp_in; exact Bool.false_ne_true hp_in
                      · split at h <;> omega
                  · exfalso; rw [Nat.mod_eq_of_lt (by omega)] at hfwd; omega
                · by_cases hp1 : (S.f p).1.val = 1
                  · exfalso
                    have hq0 : (S.f q).1.val = 0 := by
                      rw [hp1] at hbwd
                      by_cases hqz : (S.f q).1.val = 0
                      · exact hqz
                      · have := (S.f q).1.isLt
                        by_cases hw : (S.f q).1.val + 1 < m
                        · rw [Nat.mod_eq_of_lt hw] at hbwd; omega
                        · rw [show (S.f q).1.val + 1 = m by omega, Nat.mod_self] at hbwd; omega
                    exact no_cross_of_cCnt_zero S 0 hc0_z q p hpq.symm hq0
                      (by rw [hp1, Nat.mod_eq_of_lt (by omega : 1 < m)])
                  · exfalso
                    have := (S.f q).1.isLt
                    by_cases hw : (S.f q).1.val + 1 < m
                    · rw [Nat.mod_eq_of_lt hw] at hbwd; omega
                    · rw [show (S.f q).1.val + 1 = m by omega, Nat.mod_self] at hbwd; omega
              -- `p0 + 1` is adjacent to `p0`, so it is in `B_{i-1}` (since `w`'s ONLY two neighbors are in `B_{i-1}`)!
              have hnext_A : A (S.f ⟨p0.val + 1, by omega⟩).1.val = true := by
                have hadj := path_step_adj S p0 ⟨p0.val + 1, by omega⟩ (Or.inl rfl)
                rw [hp0] at hadj
                rcases hfq : S.f ⟨p0.val + 1, by omega⟩ with ⟨iq, aq, bq⟩
                rw [hfq] at hadj
                have hq_mk : (iq, aq, bq) = mkV m hm3 iq.val aq bq :=
                  by simp [mkV, Prod.mk.injEq, Fin.ext_iff, Nat.mod_eq_of_lt iq.isLt]
                rw [hq_mk, adj_mkV_nat_iff hm3 (by omega) iq.isLt] at hadj
                have hq_in : S.inS (mkV m hm3 iq.val aq bq) = true := (S.inS_iff _).mpr ⟨_, hfq.trans hq_mk⟩
                rcases hadj with ⟨hiq, haq, hbq⟩ | ⟨hiq, hbq⟩ | ⟨hiq, haq⟩
                · rw [hiq, haq, hbq, hw_out] at hq_in; exact (Bool.false_ne_true hq_in).elim
                · exfalso
                  have hiq_eq : iq.val = (i + 1) % m := by
                    rw [← hiq]
                    by_cases hw : i + 1 < m
                    · rw [if_pos hw, Nat.mod_eq_of_lt hw]
                    · rw [if_neg hw, show i + 1 = m by omega, Nat.mod_self]
                  have : mkV m hm3 iq.val aq bq = mkV m hm3 (i + 1) b bq :=
                    (mkV_eq_iff hm3 _ _ _ _ _ _).mpr ⟨by rw [Nat.mod_eq_of_lt iq.isLt, hiq_eq], hbq.symm, rfl⟩
                  rw [this, hno_w_next bq] at hq_in; exact Bool.false_ne_true hq_in
                · have hiq_eq : iq.val = i - 1 := by
                    split at hiq <;> omega
                  change decide (1 ≤ iq.val ∧ iq.val ≤ i - 1) = true
                  exact decide_eq_true ⟨by omega, by omega⟩
              exact trapped_walk_false S hf0 hfl A (decide_eq_false (by omega)) p0 hp0_ne0 hp0_nel hexit hnext_A
            · have : S.mCnt i = 0 := by omega
              omega
        have hsum_eq : sumRange m S.cCnt + sumRange m S.mCnt =
            (S.cCnt (m - 1) + S.mCnt 0) + (S.cCnt 0 + S.mCnt 1) +
            sumRange (m - 2) (fun j => S.cCnt (j + 1) + S.mCnt (j + 2)) := by
          have hc_eq : sumRange m S.cCnt = S.cCnt 0 + sumRange (m - 2) (fun j => S.cCnt (j + 1)) + S.cCnt (m - 1) := by
            have h1 : ∀ n, sumRange (n + 1) S.cCnt = sumRange n S.cCnt + S.cCnt n := fun _ => rfl
            have h2 : ∀ n, sumRange (n + 1) S.cCnt = S.cCnt 0 + sumRange n (fun j => S.cCnt (j + 1)) := by
              intro n; induction n with
              | zero => simp [sumRange]
              | succ k ihk =>
                change sumRange (k + 1) S.cCnt + S.cCnt (k + 1) =
                       S.cCnt 0 + (sumRange k (fun j => S.cCnt (j + 1)) + S.cCnt (k + 1))
                rw [ihk]; omega
            calc sumRange m S.cCnt = sumRange ((m - 1) + 1) S.cCnt := by congr 1; omega
              _ = sumRange (m - 1) S.cCnt + S.cCnt (m - 1) := h1 (m - 1)
              _ = sumRange ((m - 2) + 1) S.cCnt + S.cCnt (m - 1) := by congr 1; congr 1; omega
              _ = S.cCnt 0 + sumRange (m - 2) (fun j => S.cCnt (j + 1)) + S.cCnt (m - 1) := by rw [h2 (m - 2)]
          have hm_eq : sumRange m S.mCnt = S.mCnt 0 + S.mCnt 1 + sumRange (m - 2) (fun j => S.mCnt (j + 2)) := by
            have h2 : ∀ n, sumRange (n + 2) S.mCnt = S.mCnt 0 + S.mCnt 1 + sumRange n (fun j => S.mCnt (j + 2)) := by
              intro n; induction n with
              | zero => simp [sumRange]
              | succ k ihk =>
                change sumRange (k + 2) S.mCnt + S.mCnt (k + 2) =
                       S.mCnt 0 + S.mCnt 1 + (sumRange k (fun j => S.mCnt (j + 2)) + S.mCnt (k + 2))
                rw [ihk]; omega
            calc sumRange m S.mCnt = sumRange ((m - 2) + 2) S.mCnt := by congr 1; omega
              _ = S.mCnt 0 + S.mCnt 1 + sumRange (m - 2) (fun j => S.mCnt (j + 2)) := h2 (m - 2)
          rw [hc_eq, hm_eq, sumRange_add]; omega
        have hsum_mid : sumRange (m - 2) (fun j => S.cCnt (j + 1) + S.mCnt (j + 2)) ≤ 2 * (m - 2) := by
          calc sumRange (m - 2) (fun j => S.cCnt (j + 1) + S.mCnt (j + 2))
              ≤ sumRange (m - 2) (fun _ => 2) := sumRange_le fun j hj => by
                simpa [show j + 2 - 1 = j + 1 by omega] using hpair (j + 2) (by omega) (by omega)
            _ = 2 * (m - 2) := by rw [sumRange_const, Nat.mul_comm]
        have hm1_le := hmle_nz 1 (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
        omega
      · -- Subcase A2: `cCnt (m - 1) = 0, cCnt 0 = 2`
        -- Prove `mCnt 0 ≤ 2` directly and `mCnt i = 0` for ALL `1 ≤ i < m`!
        have hm_all0 : ∀ i : Nat, 1 ≤ i → i < m → S.mCnt i = 0 := fun i hi1 him => by
          by_cases hpos : 1 ≤ S.mCnt i
          · exfalso
            have hci2 : S.cCnt i = 2 := by
              have := cCnt_ge_two_of_mCnt_pos_path S hf0 hfl i (by rw [Nat.mod_eq_of_lt him]; omega) hpos
              rcases heven i with hz | h2 <;> omega
            by_cases hlast : i = m - 1
            · rw [hlast, hcl_z] at hci2; omega
            · -- `1 ≤ i ≤ m - 2`, `mCnt i = 1`, `cCnt i = 2`: `i^{a,0}-i^{a,1}` traps a walk in `[i+1, m-1]`!
              have hmi1 : S.mCnt i = 1 := by
                have := hmle_nz i (by rw [Nat.mod_eq_of_lt him]; omega); omega
              have ha_ex : ∃ a : Bool, S.inS (mkV m hm3 i a false) = true ∧ S.inS (mkV m hm3 i a true) = true := by
                unfold InducedSub.mCnt at hmi1
                cases hA : S.inS (mkV m hm3 i false false) <;> cases hB : S.inS (mkV m hm3 i false true) <;>
                cases hC : S.inS (mkV m hm3 i true false) <;> cases hD : S.inS (mkV m hm3 i true true) <;>
                simp [hA, hB, hC, hD] at hmi1 ⊢
              rcases ha_ex with ⟨a, hma0, hma1⟩
              have hno_prev : ∀ c : Bool, S.inS (mkV m hm3 (i + m - 1) c a) = false :=
                S.match_blocks_prev i a hma0 hma1
              -- Both `i^{a,0}` and `i^{a,1}` have their second neighbor in `B_{i+1}`, consuming all of `cCnt i = 2`!
              have hh_eq1 : ∀ x : Bool, S.hCnt i x = 1 := fun x => by
                have hd := deg_mkV_path S hf0 hfl i a x (by cases x <;> assumption)
                rw [if_neg (show ¬ (i % m = 0 ∧ _) from fun hc => by rw [Nat.mod_eq_of_lt him] at hc; omega),
                    hno_prev false, hno_prev true] at hd
                have hge : 1 ≤ S.hCnt i x := by
                  have hex : S.inS (mkV m hm3 (i + 1) x false) = true ∨ S.inS (mkV m hm3 (i + 1) x true) = true := by
                    cases hf' : S.inS (mkV m hm3 (i + 1) x false) <;> cases ht' : S.inS (mkV m hm3 (i + 1) x true)
                    · rw [hf', ht'] at hd; cases x <;> simp [hma0, hma1] at hd
                    · right; rfl
                    · left; rfl
                    · left; rfl
                  rcases hex with h | h <;> unfold InducedSub.hCnt <;> cases a <;> cases x <;>
                    simp [hma0, hma1, h] <;> omega
                unfold InducedSub.cCnt at hci2
                have h0' : 1 ≤ S.hCnt i false := by
                  have hd0 := deg_mkV_path S hf0 hfl i a false hma0
                  rw [if_neg (show ¬ (i % m = 0 ∧ _) from fun hc => by rw [Nat.mod_eq_of_lt him] at hc; omega), hno_prev false, hno_prev true] at hd0
                  have hex : S.inS (mkV m hm3 (i + 1) false false) = true ∨ S.inS (mkV m hm3 (i + 1) false true) = true := by
                    cases hf' : S.inS (mkV m hm3 (i + 1) false false) <;> cases ht' : S.inS (mkV m hm3 (i + 1) false true)
                    · rw [hf', ht'] at hd0; simp [hma1] at hd0
                    · right; rfl
                    · left; rfl
                    · left; rfl
                  rcases hex with h | h <;> unfold InducedSub.hCnt <;> cases a <;> simp [hma0, h] <;> omega
                have h1' : 1 ≤ S.hCnt i true := by
                  have hd1 := deg_mkV_path S hf0 hfl i a true hma1
                  rw [if_neg (show ¬ (i % m = 0 ∧ _) from fun hc => by rw [Nat.mod_eq_of_lt him] at hc; omega), hno_prev false, hno_prev true] at hd1
                  have hex : S.inS (mkV m hm3 (i + 1) true false) = true ∨ S.inS (mkV m hm3 (i + 1) true true) = true := by
                    cases hf' : S.inS (mkV m hm3 (i + 1) true false) <;> cases ht' : S.inS (mkV m hm3 (i + 1) true true)
                    · rw [hf', ht'] at hd1; simp [hma0] at hd1
                    · right; rfl
                    · left; rfl
                    · left; rfl
                  rcases hex with h | h <;> unfold InducedSub.hCnt <;> cases a <;> simp [hma1, h] <;> omega
                cases x <;> omega
              -- NO vertex `i^{!a, x}` has an edge to `B_{i+1}`!
              have hno_na : ∀ x d : Bool, S.inS (mkV m hm3 i (!a) x) = true →
                  S.inS (mkV m hm3 (i + 1) x d) = false := fun x d hna => by
                cases hd : S.inS (mkV m hm3 (i + 1) x d)
                · rfl
                · exfalso
                  have hge2 : 2 ≤ S.hCnt i x := by
                    have hma_x : S.inS (mkV m hm3 i a x) = true := by cases x <;> assumption
                    unfold InducedSub.hCnt
                    cases a <;> cases x <;> cases d <;> simp_all <;> omega
                  have := hh_eq1 x; omega
              -- Walk from `i^{a, 0}` and `i^{a, 1}`: they are adjacent in `S`, so `|p0 - p1| = 1`!
              rcases (S.inS_iff _).mp hma0 with ⟨p0, hp0⟩
              rcases (S.inS_iff _).mp hma1 with ⟨p1, hp1⟩
              have hp01 : p0.val + 1 = p1.val ∨ p1.val + 1 = p0.val := by
                have hadj : (Gm m hm3).adj (S.f p0) (S.f p1) := by
                  rw [hp0, hp1]; exact (adj_mkV_iff hm3 _ _ _ _ _ _).mpr (Or.inl ⟨rfl, rfl, rfl⟩)
                have := (S.adj_iff p0 p1).mp hadj
                simpa [SimpleGraph.pathAdj] using this
              have hp0_ne0 : p0.val ≠ 0 := fun h => by
                have heq : mkV m hm3 i a false = mkV m hm3 0 false false := by
                  rw [← hp0, show p0 = ⟨0, by omega⟩ from Fin.ext h]; exact hf0
                have := (mkV_eq_iff hm3 _ _ _ _ _ _).mp heq
                rw [Nat.mod_eq_of_lt him, Nat.zero_mod] at this; omega
              have hp0_nel : p0.val ≠ 2 * t - 1 := fun h => by
                have heq : mkV m hm3 i a false = mkV m hm3 0 true true := by
                  rw [← hp0, show p0 = ⟨2 * t - 1, by omega⟩ from Fin.ext h]; exact hfl
                have := (mkV_eq_iff hm3 _ _ _ _ _ _).mp heq
                rw [Nat.mod_eq_of_lt him, Nat.zero_mod] at this; omega
              have hp1_ne0 : p1.val ≠ 0 := fun h => by
                have heq : mkV m hm3 i a true = mkV m hm3 0 false false := by
                  rw [← hp1, show p1 = ⟨0, by omega⟩ from Fin.ext h]; exact hf0
                have := (mkV_eq_iff hm3 _ _ _ _ _ _).mp heq
                rw [Nat.mod_eq_of_lt him, Nat.zero_mod] at this; omega
              have hp1_nel : p1.val ≠ 2 * t - 1 := fun h => by
                have heq : mkV m hm3 i a true = mkV m hm3 0 true true := by
                  rw [← hp1, show p1 = ⟨2 * t - 1, by omega⟩ from Fin.ext h]; exact hfl
                have := (mkV_eq_iff hm3 _ _ _ _ _ _).mp heq
                rw [Nat.mod_eq_of_lt him, Nat.zero_mod] at this; omega
              -- Set `A = {x | i + 1 ≤ x ∧ x ≤ m - 1}`! Every edge leaving `A` enters `{p0, p1}`!
              -- And whichever of `{p0, p1}` is further from the other walks straight into `A` and is trapped!
              let A : Nat → Bool := fun x => decide (i + 1 ≤ x ∧ x ≤ m - 1)
              have hexit2 : ∀ (p q : Fin (2 * t)), (p.val + 1 = q.val ∨ q.val + 1 = p.val) →
                  A (S.f p).1.val = true → A (S.f q).1.val = false → q = p0 ∨ q = p1 := by
                intro p q hpq hpA hqA
                have hp_b := of_decide_eq_true hpA
                have hq_b := of_decide_eq_false hqA
                rcases step_block_adj S p q hpq with heq | hfwd | hbwd
                · omega
                · by_cases hpm : (S.f p).1.val = m - 1
                  · exfalso
                    have hq0 : (S.f q).1.val = 0 := by
                      rw [hpm, show m - 1 + 1 = m by omega, Nat.mod_self] at hfwd; exact hfwd
                    exact no_cross_of_cCnt_zero S (m - 1) hcl_z p q hpq
                      (by rw [hpm, Nat.mod_eq_of_lt (by omega)])
                      (by rw [hq0, show m - 1 + 1 = m by omega, Nat.mod_self])
                  · exfalso; rw [Nat.mod_eq_of_lt (by omega)] at hfwd; omega
                · by_cases hpi1 : (S.f p).1.val = i + 1
                  · have hqi : (S.f q).1.val = i := by
                      have := (S.f q).1.isLt
                      by_cases hw : (S.f q).1.val + 1 < m
                      · rw [Nat.mod_eq_of_lt hw] at hbwd; omega
                      · rw [show (S.f q).1.val + 1 = m by omega, Nat.mod_self] at hbwd; omega
                    rcases hfp : S.f p with ⟨ip, ap, bp⟩
                    rcases hfq : S.f q with ⟨iq, aq, bq⟩
                    rw [hfp] at hpi1; rw [hfq] at hqi; dsimp only at hpi1 hqi
                    have hp_mk : (ip, ap, bp) = mkV m hm3 (i + 1) ap bp :=
                      by simp [mkV, Prod.mk.injEq, Fin.ext_iff, hpi1, Nat.mod_eq_of_lt (by omega : i + 1 < m)]
                    have hq_mk : (iq, aq, bq) = mkV m hm3 i aq bq :=
                      by simp [mkV, Prod.mk.injEq, Fin.ext_iff, hqi, Nat.mod_eq_of_lt him]
                    have hp_in : S.inS (mkV m hm3 (i + 1) ap bp) = true := (S.inS_iff _).mpr ⟨p, hfp.trans hp_mk⟩
                    have hq_in : S.inS (mkV m hm3 i aq bq) = true := (S.inS_iff _).mpr ⟨q, hfq.trans hq_mk⟩
                    have hadj := path_step_adj S q p hpq.symm
                    rw [hfq, hfp, hq_mk, hp_mk, adj_mkV_nat_iff hm3 him (by omega)] at hadj
                    have hb_eq : bq = ap := by
                      rcases hadj with ⟨h, _, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
                      · omega
                      · exact h
                      · split at h <;> omega
                    by_cases haq : aq = a
                    · cases bq
                      · left; exact S.inj q p0 (by rw [hfq, hp0, hq_mk, haq])
                      · right; exact S.inj q p1 (by rw [hfq, hp1, hq_mk, haq])
                    · exfalso
                      have haq' : aq = !a := by cases aq <;> cases a <;> simp_all
                      rw [hb_eq, haq'] at hq_in
                      rw [hno_na ap bp hq_in] at hp_in; exact Bool.false_ne_true hp_in
                  · exfalso
                    have := (S.f q).1.isLt
                    by_cases hw : (S.f q).1.val + 1 < m
                    · rw [Nat.mod_eq_of_lt hw] at hbwd; omega
                    · rw [show (S.f q).1.val + 1 = m by omega, Nat.mod_self] at hbwd; omega
              -- Helper: given `p ∈ {p0, p1}` and `q` adjacent to `p` with `q ∉ {p0, p1}`, `q` is in `A`!
              have hstep_in_A : ∀ (p q : Fin (2 * t)) (x : Bool),
                  S.f p = mkV m hm3 i a x → (p.val + 1 = q.val ∨ q.val + 1 = p.val) →
                  S.f q ≠ mkV m hm3 i a (!x) → A (S.f q).1.val = true := by
                intro p q x hfp hpq hne_q
                have hadj := path_step_adj S p q hpq
                rw [hfp] at hadj
                rcases hfq : S.f q with ⟨iq, aq, bq⟩
                rw [hfq] at hadj hne_q
                have hq_mk : (iq, aq, bq) = mkV m hm3 iq.val aq bq :=
                  by simp [mkV, Prod.mk.injEq, Fin.ext_iff, Nat.mod_eq_of_lt iq.isLt]
                have hq_in : S.inS (mkV m hm3 iq.val aq bq) = true := (S.inS_iff _).mpr ⟨q, hfq.trans hq_mk⟩
                rw [hq_mk, adj_mkV_nat_iff hm3 him iq.isLt] at hadj
                rcases hadj with ⟨hiq, haq, hbq⟩ | ⟨hiq, _⟩ | ⟨hiq, ha_eq⟩
                · exact (hne_q (by rw [hq_mk, hiq, haq, hbq])).elim
                · rw [if_pos (by omega)] at hiq
                  change decide (i + 1 ≤ iq.val ∧ iq.val ≤ m - 1) = true
                  exact decide_eq_true ⟨by omega, by omega⟩
                · exfalso
                  have hprev_eq : (i + m - 1) % m = iq.val := by
                    have hq_lt := iq.isLt
                    by_cases hw : iq.val + 1 < m
                    · rw [if_pos hw] at hiq
                      rw [show i + m - 1 = iq.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hq_lt]
                    · rw [if_neg hw] at hiq; omega
                  have : mkV m hm3 iq.val aq bq = mkV m hm3 (i + m - 1) aq a :=
                    (mkV_eq_iff hm3 _ _ _ _ _ _).mpr ⟨by rw [Nat.mod_eq_of_lt iq.isLt, hprev_eq], rfl, ha_eq⟩
                  rw [this, hno_prev aq] at hq_in; exact Bool.false_ne_true hq_in
              rcases hp01 with hfwd01 | hbwd01
              · -- `p0 + 1 = p1`, so walk forward from `p1` (trapped in `A` because `p0 < p1`!)
                have hin_next : A (S.f ⟨p1.val + 1, by omega⟩).1.val = true :=
                  hstep_in_A p1 ⟨p1.val + 1, by omega⟩ true hp1 (Or.inl rfl)
                    (fun h => by have := congrArg Fin.val (S.inj _ _ (h.trans hp0.symm)); dsimp only at this; omega)
                have hall : ∀ d (hd : p1.val + 1 + d < 2 * t), A (S.f ⟨p1.val + 1 + d, hd⟩).1.val = true := by
                  intro d; induction d with
                  | zero => intro _; exact hin_next
                  | succ d ih =>
                    intro hlt'
                    cases hc : A (S.f ⟨p1.val + 1 + (d + 1), hlt'⟩).1.val
                    · rcases hexit2 ⟨p1.val + 1 + d, by omega⟩ ⟨p1.val + 1 + (d + 1), hlt'⟩
                        (Or.inl rfl) (ih (by omega)) hc with he | he <;>
                        (have := congrArg Fin.val he; dsimp only at this; omega)
                    · rfl
                have hp1_lt := p1.isLt
                have hfin := hall (2 * t - 1 - (p1.val + 1)) (by omega)
                rw [show (⟨p1.val + 1 + (2 * t - 1 - (p1.val + 1)), by omega⟩ : Fin (2 * t)) = ⟨2 * t - 1, by omega⟩ from Fin.ext (by dsimp only; omega)] at hfin
                change A (f ⟨2 * t - 1, by omega⟩).1.val = true at hfin
                rw [hfl] at hfin
                simp [A, mkV] at hfin
              · -- `p1 + 1 = p0`, so walk forward from `p0` (trapped in `A` because `p1 < p0`!)
                have hin_next : A (S.f ⟨p0.val + 1, by omega⟩).1.val = true :=
                  hstep_in_A p0 ⟨p0.val + 1, by omega⟩ false hp0 (Or.inl rfl)
                    (fun h => by have := congrArg Fin.val (S.inj _ _ (h.trans hp1.symm)); dsimp only at this; omega)
                have hall : ∀ d (hd : p0.val + 1 + d < 2 * t), A (S.f ⟨p0.val + 1 + d, hd⟩).1.val = true := by
                  intro d; induction d with
                  | zero => intro _; exact hin_next
                  | succ d ih =>
                    intro hlt'
                    cases hc : A (S.f ⟨p0.val + 1 + (d + 1), hlt'⟩).1.val
                    · rcases hexit2 ⟨p0.val + 1 + d, by omega⟩ ⟨p0.val + 1 + (d + 1), hlt'⟩
                        (Or.inl rfl) (ih (by omega)) hc with he | he <;>
                        (have := congrArg Fin.val he; dsimp only at this; omega)
                    · rfl
                have hp0_lt := p0.isLt
                have hfin := hall (2 * t - 1 - (p0.val + 1)) (by omega)
                rw [show (⟨p0.val + 1 + (2 * t - 1 - (p0.val + 1)), by omega⟩ : Fin (2 * t)) = ⟨2 * t - 1, by omega⟩ from Fin.ext (by dsimp only; omega)] at hfin
                change A (f ⟨2 * t - 1, by omega⟩).1.val = true at hfin
                rw [hfl] at hfin
                simp [A, mkV] at hfin
          · omega
        have hsum_c : sumRange m S.cCnt ≤ 2 * (m - 1) := by
          have : sumRange m S.cCnt = sumRange (m - 1) S.cCnt + S.cCnt (m - 1) := by
            have heq : sumRange m S.cCnt = sumRange ((m - 1) + 1) S.cCnt := by congr 1; omega
            exact heq
          rw [this, hcl_z, Nat.add_zero]
          calc sumRange (m - 1) S.cCnt
              ≤ sumRange (m - 1) (fun _ => 2) := sumRange_le fun i _ => by
                rcases heven i with hz | h2 <;> omega
            _ = 2 * (m - 1) := by rw [sumRange_const, Nat.mul_comm]
        have hsum_m : sumRange m S.mCnt = S.mCnt 0 := by
          have h2 : ∀ n, sumRange (n + 1) S.mCnt = S.mCnt 0 + sumRange n (fun j => S.mCnt (j + 1)) := by
            intro n; induction n with
            | zero => simp [sumRange]
            | succ k ihk =>
              change sumRange (k + 1) S.mCnt + S.mCnt (k + 1) =
                     S.mCnt 0 + (sumRange k (fun j => S.mCnt (j + 1)) + S.mCnt (k + 1))
              rw [ihk]; omega
          have heq : sumRange m S.mCnt = sumRange ((m - 1) + 1) S.mCnt := by congr 1; omega
          rw [heq, h2 (m - 1),
              sumRange_zero_of_all fun j hj => hm_all0 (j + 1) (by omega) (by omega), Nat.add_zero]
        have hm0_le2 : S.mCnt 0 ≤ 2 := by unfold InducedSub.mCnt; split <;> split <;> omega
        omega
    · -- Odd parity: `cCnt i ∈ {1, 3}`, `cCnt 0 = 1`, `cCnt (m - 1) = 1`!
      have hodd : ∀ j, S.cCnt j = 1 ∨ S.cCnt j = 3 := fun j => by
        have := hpar j; have := hcle j; omega
      have hc0_1 : S.cCnt 0 = 1 := by rcases hodd 0 with h | h <;> rcases hodd (m - 1) with h' | h' <;> omega
      have hcl_1 : S.cCnt (m - 1) = 1 := by omega
      -- `mCnt 0 ≤ 1` (if `mCnt 0 = 2`, both `0^{01}, 0^{10}` exit to `B_1`, forcing `cCnt 0 ≥ 2`, contradiction!)
      have hm0_le1 : S.mCnt 0 ≤ 1 := by
        by_cases h2 : S.mCnt 0 = 2
        · exfalso
          have h01 : S.inS (mkV m hm3 0 false true) = true := by
            unfold InducedSub.mCnt at h2
            cases hA : S.inS (mkV m hm3 0 false false) <;> cases hB : S.inS (mkV m hm3 0 false true) <;>
            cases hC : S.inS (mkV m hm3 0 true false) <;> cases hD : S.inS (mkV m hm3 0 true true) <;>
            simp [hA, hB, hC, hD] at h2 ⊢
          have h10 : S.inS (mkV m hm3 0 true false) = true := by
            unfold InducedSub.mCnt at h2
            cases hA : S.inS (mkV m hm3 0 false false) <;> cases hB : S.inS (mkV m hm3 0 false true) <;>
            cases hC : S.inS (mkV m hm3 0 true false) <;> cases hD : S.inS (mkV m hm3 0 true true) <;>
            simp [hA, hB, hC, hD] at h2 ⊢
          have hno_p : ∀ c a : Bool, S.inS (mkV m hm3 (0 + m - 1) c a) = false := fun c a => by
            cases a
            · exact S.match_blocks_prev 0 false hin00 h01 c
            · exact S.match_blocks_prev 0 true h10 hin11 c
          have hh0 : 1 ≤ S.hCnt 0 false := by
            have hd := deg_mkV_path S hf0 hfl 0 true false h10
            rw [hno_p false true, hno_p true true] at hd
            simp only [Nat.zero_mod, Bool.true_eq_false, Bool.false_eq_true, and_false, or_self,
              ↓reduceIte, Bool.not_false, hin11] at hd
            have hex : S.inS (mkV m hm3 1 false false) = true ∨ S.inS (mkV m hm3 1 false true) = true := by
              cases hA : S.inS (mkV m hm3 1 false false) <;> cases hB : S.inS (mkV m hm3 1 false true)
              · simp [hA, hB] at hd
              · right; rfl
              · left; rfl
              · left; rfl
            rcases hex with h | h <;> unfold InducedSub.hCnt <;> simp [h10, h] <;> omega
          have hh1 : 1 ≤ S.hCnt 0 true := by
            have hd := deg_mkV_path S hf0 hfl 0 false true h01
            rw [hno_p false false, hno_p true false] at hd
            simp only [Nat.zero_mod, Bool.false_eq_true, Bool.true_eq_false, and_false, or_self,
              ↓reduceIte, Bool.not_true, hin00] at hd
            have hex : S.inS (mkV m hm3 1 true false) = true ∨ S.inS (mkV m hm3 1 true true) = true := by
              cases hA : S.inS (mkV m hm3 1 true false) <;> cases hB : S.inS (mkV m hm3 1 true true)
              · simp [hA, hB] at hd
              · right; rfl
              · left; rfl
              · left; rfl
            rcases hex with h | h <;> unfold InducedSub.hCnt <;> simp [h01, h] <;> omega
          unfold InducedSub.cCnt at hc0_1; omega
        · have : S.mCnt 0 ≤ 2 := by unfold InducedSub.mCnt; split <;> split <;> omega
          omega
      -- For `1 ≤ i < m`: `mCnt i = 1 ↔ cCnt i = 3`!
      have hm_iff_c3 : ∀ i : Nat, 1 ≤ i → i < m → (S.mCnt i = 1 ↔ S.cCnt i = 3) := fun i hi1 him => by
        constructor
        · intro h1
          have := cCnt_ge_two_of_mCnt_pos_path S hf0 hfl i (by rw [Nat.mod_eq_of_lt him]; omega) (by omega)
          rcases hodd i with h | h <;> omega
        · intro hc3
          have hh0 := S.hCnt_le_two i false; have hh1 := S.hCnt_le_two i true
          have h_ot : ∃ b : Bool, S.hCnt i b = 2 ∧ S.hCnt i (!b) = 1 := by
            unfold InducedSub.cCnt at hc3
            by_cases h0' : S.hCnt i false = 2
            · exact ⟨false, h0', by change S.hCnt i true = 1; omega⟩
            · exact ⟨true, by omega, by change S.hCnt i false = 1; omega⟩
          rcases h_ot with ⟨b, hb2, hnb1⟩
          rcases (S.hCnt_eq_two_iff i b).mp hb2 with ⟨u0, u1, _⟩
          have ha_ex : ∃ a : Bool, S.inS (mkV m hm3 i a (!b)) = true := by
            unfold InducedSub.hCnt at hnb1
            cases hA : S.inS (mkV m hm3 i false (!b)) <;> cases hB : S.inS (mkV m hm3 i true (!b))
            · simp [hA, hB] at hnb1
            · exact ⟨true, hB⟩
            · exact ⟨false, hA⟩
            · exact ⟨false, hA⟩
          rcases ha_ex with ⟨a, ha⟩
          have hge : 1 ≤ S.mCnt i := by
            unfold InducedSub.mCnt
            cases a <;> cases b <;>
              simp only [Bool.not_false, Bool.not_true] at ha <;>
              simp [u0, u1, ha]
          have := hmle_nz i (by rw [Nat.mod_eq_of_lt him]; omega); omega
      -- Gap-1 and Gap-2 exclusions for `S_3 = {i ∈ [1, m-2] | cCnt i = 3}`!
      let p3 : Nat → Bool := fun i => decide (S.cCnt i = 3)
      have hgap1 : ∀ i, 1 ≤ i → i + 1 < 1 + (m - 2) → p3 i = true → p3 (i + 1) = false := by
        intro i hi1 hi2 hi
        cases h1 : p3 (i + 1)
        · rfl
        · exfalso
          have hc0 := of_decide_eq_true hi
          have hc1 := of_decide_eq_true h1
          have hm1 := (hm_iff_c3 (i + 1) (by omega) (by omega)).mpr hc1
          have hb := block_handshake_path S hf0 hfl (i + 1)
          have hprev : S.cCnt (i + 1 + m - 1) = 3 := by
            rw [← S.cCnt_mod (i + 1 + m - 1), show i + 1 + m - 1 = i + m by omega,
                Nat.add_mod_right, S.cCnt_mod]; exact hc0
          rw [hprev, hc1, hm1, if_neg (by rw [Nat.mod_eq_of_lt (by omega)]; omega)] at hb
          have hb4 : S.bCnt (i + 1) = 4 := by omega
          have hm2 : S.mCnt (i + 1) = 2 := by
            unfold InducedSub.bCnt at hb4; unfold InducedSub.mCnt
            cases hA : S.inS (mkV m hm3 (i + 1) false false) <;> cases hB : S.inS (mkV m hm3 (i + 1) false true) <;>
            cases hC : S.inS (mkV m hm3 (i + 1) true false) <;> cases hD : S.inS (mkV m hm3 (i + 1) true true) <;>
            simp [hA, hB, hC, hD] at hb4 ⊢
          have := hmle_nz (i + 1) (by rw [Nat.mod_eq_of_lt (by omega)]; omega); omega
      have hgap2 : ∀ i, 1 ≤ i → i + 2 < 1 + (m - 2) → p3 i = true → p3 (i + 2) = false := by
        intro i hi1 hi2 hi
        cases h2 : p3 (i + 2)
        · rfl
        · exfalso
          have hc0 := of_decide_eq_true hi
          have hc2 := of_decide_eq_true h2
          have hh0 := S.hCnt_le_two i false; have hh1 := S.hCnt_le_two i true
          have hb_ex : ∃ b : Bool, S.hCnt i b = 2 := by
            unfold InducedSub.cCnt at hc0
            by_cases h0' : S.hCnt i false = 2
            · exact ⟨false, h0'⟩
            · exact ⟨true, by omega⟩
          rcases hb_ex with ⟨b, hb2⟩
          rcases (S.hCnt_eq_two_iff i b).mp hb2 with ⟨u0, u1, hd_ex⟩
          have hd_in : ∃ d : Bool, S.inS (mkV m hm3 (i + 1) b d) = true := by
            rcases hd_ex with ⟨hxd, _⟩ | ⟨_, hxd⟩
            · exact ⟨false, hxd⟩
            · exact ⟨true, hxd⟩
          rcases hd_in with ⟨d, hxd'⟩
          have hh2_0 := S.hCnt_le_two (i + 2) false; have hh2_1 := S.hCnt_le_two (i + 2) true
          have hb2_ex : ∃ b' : Bool, S.hCnt (i + 2) b' = 2 ∧ S.hCnt (i + 2) (!b') = 1 := by
            unfold InducedSub.cCnt at hc2
            by_cases h0' : S.hCnt (i + 2) false = 2
            · exact ⟨false, h0', by change S.hCnt (i + 2) true = 1; omega⟩
            · exact ⟨true, by omega, by change S.hCnt (i + 2) false = 1; omega⟩
          rcases hb2_ex with ⟨b', hb2', hnb2'⟩
          rcases (S.hCnt_eq_two_iff (i + 2) b').mp hb2' with ⟨w0, w1, _⟩
          have ha2_ex : ∃ a' : Bool, S.inS (mkV m hm3 (i + 2) a' (!b')) = true := by
            unfold InducedSub.hCnt at hnb2'
            cases hA : S.inS (mkV m hm3 (i + 2) false (!b')) <;> cases hB : S.inS (mkV m hm3 (i + 2) true (!b'))
            · simp [hA, hB] at hnb2'
            · exact ⟨true, hB⟩
            · exact ⟨false, hA⟩
            · exact ⟨false, hA⟩
          rcases ha2_ex with ⟨a', hwa'⟩
          have h_cov : ∃ e : Bool, S.inS (mkV m hm3 (i + 2) d e) = true := by
            by_cases heq : d = a'
            · exact ⟨!b', heq ▸ hwa'⟩
            · cases d <;> first | exact ⟨b', w0⟩ | exact ⟨b', w1⟩
          rcases h_cov with ⟨e, hwe⟩
          exact S.no_three_neighbors_inS hxd' u0 u1 hwe
            (fun h => Bool.false_ne_true ((mkV_eq_iff hm3 _ _ _ _ _ _).mp h).2.1)
            (fun h => by
              have := ((mkV_eq_iff hm3 _ _ _ _ _ _).mp h).1
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega)
            (fun h => by
              have := ((mkV_eq_iff hm3 _ _ _ _ _ _).mp h).1
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega)
            ((adj_mkV_iff hm3 _ _ _ _ _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
            ((adj_mkV_iff hm3 _ _ _ _ _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
            ((adj_mkV_iff hm3 _ _ _ _ _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      let r := sumRange (m - 2) (fun j => if p3 (1 + j) then 1 else 0)
      have h3r_le : 3 * r ≤ m := by
        have := @three_mul_countRange_le_range m p3 1 (m - 2) hgap1 hgap2
        omega
      have hsum_c : sumRange m S.cCnt = m + 2 * r := by
        have hsplit : sumRange m S.cCnt = S.cCnt 0 + sumRange (m - 2) (fun j => S.cCnt (1 + j)) + S.cCnt (m - 1) := by
          have h1 : ∀ n, sumRange (n + 1) S.cCnt = sumRange n S.cCnt + S.cCnt n := fun _ => rfl
          have h2 : ∀ n, sumRange (n + 1) S.cCnt = S.cCnt 0 + sumRange n (fun j => S.cCnt (1 + j)) := by
            intro n; induction n with
            | zero => simp [sumRange]
            | succ k ihk =>
              change sumRange (k + 1) S.cCnt + S.cCnt (k + 1) =
                     S.cCnt 0 + (sumRange k (fun j => S.cCnt (1 + j)) + S.cCnt (1 + k))
              rw [ihk, show 1 + k = k + 1 by omega]; omega
          calc sumRange m S.cCnt = sumRange ((m - 1) + 1) S.cCnt := by congr 1; omega
            _ = sumRange (m - 1) S.cCnt + S.cCnt (m - 1) := h1 (m - 1)
            _ = sumRange ((m - 2) + 1) S.cCnt + S.cCnt (m - 1) := by congr 1; congr 1; omega
            _ = S.cCnt 0 + sumRange (m - 2) (fun j => S.cCnt (1 + j)) + S.cCnt (m - 1) := by rw [h2 (m - 2)]
        have hmid : sumRange (m - 2) (fun j => S.cCnt (1 + j)) = (m - 2) + 2 * r := by
          have he : sumRange (m - 2) (fun j => S.cCnt (1 + j)) =
              sumRange (m - 2) (fun j => 1 + 2 * (if p3 (1 + j) then 1 else 0)) :=
            sumRange_congr fun j _ => by
              rcases hodd (1 + j) with h1' | h3'
              · simp [p3, h1']
              · simp [p3, h3']
          rw [he, sumRange_add, sumRange_const, Nat.mul_one, sumRange_mul_left]
        rw [hsplit, hc0_1, hcl_1, hmid]; omega
      have hsum_m : sumRange m S.mCnt = S.mCnt 0 + r := by
        have hsplit : sumRange m S.mCnt = S.mCnt 0 + sumRange (m - 2) (fun j => S.mCnt (1 + j)) + S.mCnt (m - 1) := by
          have h1 : ∀ n, sumRange (n + 1) S.mCnt = sumRange n S.mCnt + S.mCnt n := fun _ => rfl
          have h2 : ∀ n, sumRange (n + 1) S.mCnt = S.mCnt 0 + sumRange n (fun j => S.mCnt (1 + j)) := by
            intro n; induction n with
            | zero => simp [sumRange]
            | succ k ihk =>
              change sumRange (k + 1) S.mCnt + S.mCnt (k + 1) =
                     S.mCnt 0 + (sumRange k (fun j => S.mCnt (1 + j)) + S.mCnt (1 + k))
              rw [ihk, show 1 + k = k + 1 by omega]; omega
          calc sumRange m S.mCnt = sumRange ((m - 1) + 1) S.mCnt := by congr 1; omega
            _ = sumRange (m - 1) S.mCnt + S.mCnt (m - 1) := h1 (m - 1)
            _ = sumRange ((m - 2) + 1) S.mCnt + S.mCnt (m - 1) := by congr 1; congr 1; omega
            _ = S.mCnt 0 + sumRange (m - 2) (fun j => S.mCnt (1 + j)) + S.mCnt (m - 1) := by rw [h2 (m - 2)]
        have hm_last0 : S.mCnt (m - 1) = 0 := by
          by_cases h1' : S.mCnt (m - 1) = 1
          · have := (hm_iff_c3 (m - 1) (by omega) (by omega)).mp h1'; omega
          · have := hmle_nz (m - 1) (by rw [Nat.mod_eq_of_lt (by omega)]; omega); omega
        have hmid : sumRange (m - 2) (fun j => S.mCnt (1 + j)) = r :=
          sumRange_congr fun j hj => by
            by_cases h3' : S.cCnt (1 + j) = 3
            · simp [p3, h3', (hm_iff_c3 (1 + j) (by omega) (by omega)).mpr h3']
            · have h0' : S.mCnt (1 + j) = 0 := by
                by_cases h1' : S.mCnt (1 + j) = 1
                · exact (h3' ((hm_iff_c3 (1 + j) (by omega) (by omega)).mp h1')).elim
                · have := hmle_nz (1 + j) (by rw [Nat.mod_eq_of_lt (by omega)]; omega); omega
              simp [p3, h3', h0']
        rw [hsplit, hm_last0, hmid, Nat.add_zero]
      -- If `mCnt 0 = 0`, `∑ = m + 3r ≤ 2m`. If `mCnt 0 = 1`, neither `1` nor `m - 2` can be in `S_3`!
      by_cases hm0_z : S.mCnt 0 = 0
      · omega
      · have hm0_1 : S.mCnt 0 = 1 := by omega
        -- `S.inS 0^{01}` or `S.inS 0^{10}`!
        have h1_not3 : p3 1 = false := by
          cases h1' : p3 1
          · rfl
          · exfalso
            have hc3 := of_decide_eq_true h1'
            have hh0 := S.hCnt_le_two 1 false; have hh1 := S.hCnt_le_two 1 true
            have hb_ex : ∃ b : Bool, S.hCnt 1 b = 2 ∧ S.hCnt 1 (!b) = 1 := by
              unfold InducedSub.cCnt at hc3
              by_cases h0' : S.hCnt 1 false = 2
              · exact ⟨false, h0', by change S.hCnt 1 true = 1; omega⟩
              · exact ⟨true, by omega, by change S.hCnt 1 false = 1; omega⟩
            rcases hb_ex with ⟨b, hb2, hnb1⟩
            rcases (S.hCnt_eq_two_iff 1 b).mp hb2 with ⟨u0, u1, _⟩
            -- From `mCnt 0 = 1`: either `0^{00}, 0^{01} ∈ S` (giving `1^{0, d}` via `0^{00}`? NO, `0^{01}` touches `1^{1, d}`!),
            -- wait: `0^{00}` has degree 1, already uses `0^{01}`, so `0^{00}` has NO edges to `B_1`!
            -- So `0^{00}-0^{01}` works with `1 ∈ S_3`? Wait: `0^{01}` touches `1^{1, d}`, and `B_1` has `1^{0,b}, 1^{1,b}, 1^{a,!b}` —
            -- if `a = 1`, then `0^{01}` touches BOTH `1^{1,b}` and `1^{1,!b}` (triangle!);
            -- if `a = 0`, then `0^{11}` (degree 1) touches `1^{1,b}` (wait: `1^{1,b}` is adjacent to `0^{01}` AND `0^{11}`!),
            -- so `cCnt 0 ≥ 2`, contradicting `cCnt 0 = 1`!
            have ha_ex : ∃ a : Bool, S.inS (mkV m hm3 1 a (!b)) = true := by
              unfold InducedSub.hCnt at hnb1
              cases hA : S.inS (mkV m hm3 1 false (!b)) <;> cases hB : S.inS (mkV m hm3 1 true (!b))
              · simp [hA, hB] at hnb1
              · exact ⟨true, hB⟩
              · exact ⟨false, hA⟩
              · exact ⟨false, hA⟩
            rcases ha_ex with ⟨a, ha⟩
            -- Either `0^{01} ∈ S` (so `0^{01}` touches `1^{1, b}`!) or `0^{10} ∈ S` (so `0^{10}` touches `1^{0, b}`!)
            have h0_pair : (S.inS (mkV m hm3 0 false true) = true ∧ S.inS (mkV m hm3 0 true false) = false) ∨
                           (S.inS (mkV m hm3 0 true false) = true ∧ S.inS (mkV m hm3 0 false true) = false) := by
              unfold InducedSub.mCnt at hm0_1
              cases hA : S.inS (mkV m hm3 0 false true) <;> cases hB : S.inS (mkV m hm3 0 true false) <;>
              simp [hin00, hin11, hA, hB] at hm0_1 ⊢
            rcases h0_pair with ⟨h01, h10f⟩ | ⟨h10, h01f⟩
            · -- `0^{01}` and `0^{11}` are BOTH adjacent to `1^{1, b}`! Hence `cCnt 0 ≥ 2`, contradicting `cCnt 0 = 1`!
              have hge2 : 2 ≤ S.cCnt 0 := by
                unfold InducedSub.cCnt InducedSub.hCnt
                cases b <;> simp [h01, hin11, u1] <;> omega
              omega
            · -- `0^{00}` and `0^{10}` are BOTH adjacent to `1^{0, b}`! Hence `cCnt 0 ≥ 2`, contradicting `cCnt 0 = 1`!
              have hge2 : 2 ≤ S.cCnt 0 := by
                unfold InducedSub.cCnt InducedSub.hCnt
                cases b <;> simp [hin00, h10, u0] <;> omega
              omega
        -- `p3 1 = false` ALREADY suffices!! `S_3 ⊆ [2, m - 2]` has `len = m - 3`, so `3r ≤ (m - 3) + 2 = m - 1`!
        -- Therefore `∑ c + ∑ m = m + 3r + 1 ≤ m + (m - 1) + 1 = 2 * m`!!
        have h3r_tight : 3 * r ≤ m - 1 := by
          by_cases hm3' : m = 3
          · have hr0 : r = 0 := by
              change sumRange (m - 2) _ = 0
              rw [show m - 2 = 1 by omega]; simp [sumRange, h1_not3]
            omega
          · have hsplit_r : r = (if p3 1 then 1 else 0) + sumRange (m - 3) (fun j => if p3 (2 + j) then 1 else 0) := by
              have h2 : ∀ n, sumRange (n + 1) (fun j => if p3 (1 + j) then 1 else 0) =
                  (if p3 1 then 1 else 0) + sumRange n (fun j => if p3 (2 + j) then 1 else 0) := by
                intro n; induction n with
                | zero => simp [sumRange]
                | succ k ihk =>
                  change sumRange (k + 1) (fun j => if p3 (1 + j) then 1 else 0) + (if p3 (1 + (k + 1)) then 1 else 0) =
                         (if p3 1 then 1 else 0) + (sumRange k (fun j => if p3 (2 + j) then 1 else 0) + (if p3 (2 + k) then 1 else 0))
                  rw [ihk, show 1 + (k + 1) = 2 + k by omega]; omega
              change sumRange (m - 2) _ = _
              calc sumRange (m - 2) (fun j => if p3 (1 + j) then 1 else 0)
                  = sumRange ((m - 3) + 1) (fun j => if p3 (1 + j) then 1 else 0) := by congr 1; omega
                _ = (if p3 1 then 1 else 0) + sumRange (m - 3) (fun j => if p3 (2 + j) then 1 else 0) := h2 (m - 3)
            rw [hsplit_r, h1_not3]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            have := @three_mul_countRange_le_range m p3 2 (m - 3)
              (fun i h1 h2 => hgap1 i (by omega) (by omega))
              (fun i h1 h2 => hgap2 i (by omega) (by omega))
            omega
        omega
  omega

end IndSat.Gm
