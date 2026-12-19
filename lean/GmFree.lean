/-
  Exact `C_{2t}`-freeness characterization of `Gm m` (Proposition 3.4 of
  `02_gm_complete_theorem.md`) plus Lemma 4.2 (`3 ≤ m ≤ t - 1` fails add-sat).

  For all `t ≥ 4` and `m ≥ 3`:
    `(Gm m hm).HasInducedCycle (2 * t) ↔ m = t ∨ (t ≤ m ∧ m ≤ 2 * t ∧ m % 3 = (2 * t) % 3)`.
-/

import GmCounting

namespace IndSat.Gm

/-! ### Helper: `cCnt` counts distinct unordered edges in connection `j` -/

theorem InducedSub.cCnt_ge_three_of_distinct {m k : Nat} {hm : m ≥ 3} {isCycle : Bool}
    (S : InducedSub m k hm isCycle) (j : Nat)
    {u1 v1 u2 v2 u3 v3 : GmV m}
    (hu1 : S.inS u1 = true) (hv1 : S.inS v1 = true)
    (hu2 : S.inS u2 = true) (hv2 : S.inS v2 = true)
    (hu3 : S.inS u3 = true) (hv3 : S.inS v3 = true)
    (hb1 : u1.1.val = j % m ∧ v1.1.val = (j + 1) % m ∧ u1.2.2 = v1.2.1)
    (hb2 : u2.1.val = j % m ∧ v2.1.val = (j + 1) % m ∧ u2.2.2 = v2.2.1)
    (hb3 : u3.1.val = j % m ∧ v3.1.val = (j + 1) % m ∧ u3.2.2 = v3.2.1)
    (h12 : u1 ≠ u2 ∨ v1 ≠ v2) (h13 : u1 ≠ u3 ∨ v1 ≠ v3) (h23 : u2 ≠ u3 ∨ v2 ≠ v3) :
    3 ≤ S.cCnt j := by
  -- Express `cCnt j` as a sum over all `8` pairs `(a, b, d) ∈ Bool × Bool × Bool`!
  let e : Bool → Bool → Bool → Nat := fun a b d =>
    if S.inS (mkV m hm j a b) && S.inS (mkV m hm (j + 1) b d) then 1 else 0
  have hc_eq : S.cCnt j =
      e false false false + e false false true + e true false false + e true false true +
      (e false true false + e false true true + e true true false + e true true true) := rfl
  let p1 := (u1.2.1, u1.2.2, v1.2.2)
  let p2 := (u2.2.1, u2.2.2, v2.2.2)
  let p3 := (u3.2.1, u3.2.2, v3.2.2)
  have hmk_u : ∀ (u : GmV m), u.1.val = j % m → mkV m hm j u.2.1 u.2.2 = u := fun ⟨idx, a, b⟩ h =>
    Prod.ext (Fin.ext h.symm) rfl
  have hmk_v : ∀ (v : GmV m) (b : Bool), v.1.val = (j + 1) % m → b = v.2.1 →
      mkV m hm (j + 1) b v.2.2 = v := fun ⟨idx, c, d⟩ b h hc =>
    Prod.ext (Fin.ext h.symm) (Prod.ext hc rfl)
  have he1 : e p1.1 p1.2.1 p1.2.2 = 1 := by
    dsimp only [e, p1]; rw [hmk_u u1 hb1.1, hmk_v v1 u1.2.2 hb1.2.1 hb1.2.2, hu1, hv1]; rfl
  have he2 : e p2.1 p2.2.1 p2.2.2 = 1 := by
    dsimp only [e, p2]; rw [hmk_u u2 hb2.1, hmk_v v2 u2.2.2 hb2.2.1 hb2.2.2, hu2, hv2]; rfl
  have he3 : e p3.1 p3.2.1 p3.2.2 = 1 := by
    dsimp only [e, p3]; rw [hmk_u u3 hb3.1, hmk_v v3 u3.2.2 hb3.2.1 hb3.2.2, hu3, hv3]; rfl
  have hne_p : ∀ (x y : GmV m) (vx vy : GmV m),
      x.1.val = j % m → y.1.val = j % m →
      vx.1.val = (j + 1) % m → vy.1.val = (j + 1) % m →
      x.2.2 = vx.2.1 → y.2.2 = vy.2.1 →
      (x ≠ y ∨ vx ≠ vy) → (x.2.1, x.2.2, vx.2.2) ≠ (y.2.1, y.2.2, vy.2.2) := by
    intro x y vx vy hx hy hvx hvy hxb hyb hne heq
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨ha, hb, hd⟩
    rcases hne with hxy | hvxvy
    · exact hxy (by rw [← hmk_u x hx, ← hmk_u y hy, ha, hb])
    · exact hvxvy (by rw [← hmk_v vx x.2.2 hvx hxb, ← hmk_v vy y.2.2 hvy hyb, hb, hd])
  have n12 : p1 ≠ p2 := hne_p u1 u2 v1 v2 hb1.1 hb2.1 hb1.2.1 hb2.2.1 hb1.2.2 hb2.2.2 h12
  have n13 : p1 ≠ p3 := hne_p u1 u3 v1 v3 hb1.1 hb3.1 hb1.2.1 hb3.2.1 hb1.2.2 hb3.2.2 h13
  have n23 : p2 ≠ p3 := hne_p u2 u3 v2 v3 hb2.1 hb3.1 hb2.2.1 hb3.2.1 hb2.2.2 hb3.2.2 h23
  rw [hc_eq]
  have h_sum_ge : ∀ (x1 x2 x3 : Bool × Bool × Bool),
      x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 →
      e x1.1 x1.2.1 x1.2.2 = 1 → e x2.1 x2.2.1 x2.2.2 = 1 → e x3.1 x3.2.1 x3.2.2 = 1 →
      3 ≤ e false false false + e false false true + e true false false + e true false true +
          (e false true false + e false true true + e true true false + e true true true) := by
    intro ⟨a1, b1, d1⟩ ⟨a2, b2, d2⟩ ⟨a3, b3, d3⟩ g12 g13 g23 v1 v2 v3
    let ind : Bool → Bool → Bool → Nat := fun a b d =>
      (if (a, b, d) = (a1, b1, d1) then 1 else 0) +
      (if (a, b, d) = (a2, b2, d2) then 1 else 0) +
      (if (a, b, d) = (a3, b3, d3) then 1 else 0)
    have hle : ∀ a b d, ind a b d ≤ e a b d := fun a b d => by
      dsimp only [ind]
      by_cases h1 : (a, b, d) = (a1, b1, d1)
      · rw [if_pos h1, if_neg (fun h => g12 (h1.symm.trans h)),
            if_neg (fun h => g13 (h1.symm.trans h))]
        rcases h1 with ⟨rfl, rfl, rfl⟩; rw [v1]; omega
      · by_cases h2 : (a, b, d) = (a2, b2, d2)
        · rw [if_neg h1, if_pos h2, if_neg (fun h => g23 (h2.symm.trans h))]
          rcases h2 with ⟨rfl, rfl, rfl⟩; rw [v2]; omega
        · by_cases h3 : (a, b, d) = (a3, b3, d3)
          · rw [if_neg h1, if_neg h2, if_pos h3]
            rcases h3 with ⟨rfl, rfl, rfl⟩; rw [v3]; omega
          · simp [h1, h2, h3]
    have htot :
        ind false false false + ind false false true + ind true false false + ind true false true +
        (ind false true false + ind false true true + ind true true false + ind true true true) = 3 := by
      have hsingle : ∀ (t : Bool × Bool × Bool),
          (if (false, false, false) = t then 1 else 0) +
          (if (false, false, true) = t then 1 else 0) +
          (if (true, false, false) = t then 1 else 0) +
          (if (true, false, true) = t then 1 else 0) +
          ((if (false, true, false) = t then 1 else 0) +
           (if (false, true, true) = t then 1 else 0) +
           (if (true, true, false) = t then 1 else 0) +
           (if (true, true, true) = t then 1 else 0)) = 1 := by
        rintro ⟨a, b, d⟩; cases a <;> cases b <;> cases d <;> rfl
      have s1 := hsingle (a1, b1, d1)
      have s2 := hsingle (a2, b2, d2)
      have s3 := hsingle (a3, b3, d3)
      dsimp only [ind]; omega
    have l000 := hle false false false; have l001 := hle false false true
    have l100 := hle true false false;  have l101 := hle true false true
    have l010 := hle false true false;  have l011 := hle false true true
    have l110 := hle true true false;   have l111 := hle true true true
    omega
  exact h_sum_ge p1 p2 p3 n12 n13 n23 he1 he2 he3

/-! ### Core parity obstruction: `odd_of_match_even_c` (Lemma 3.3 + Case 1 of Prop. 3.4!) -/

/-- In an induced cycle `S` (`k ≥ 7`), suppose block `i` has a matching edge (`mCnt i = 1`)
    and `cCnt j ∈ {0, 2}` for all `j`. Then `k` MUST be odd! -/
theorem odd_of_match_even_c {m k : Nat} {hm : m ≥ 3} (S : InducedSub m k hm true)
    (hk7 : k ≥ 7) (heven : ∀ j, S.cCnt j = 0 ∨ S.cCnt j = 2)
    (i : Nat) (hmi : S.mCnt i = 1) :
    k % 2 = 1 := by
  have hk := S.hk
  have ha_ex : ∃ a : Bool,
      S.inS (mkV m hm i a false) = true ∧ S.inS (mkV m hm i a true) = true := by
    unfold InducedSub.mCnt at hmi
    cases h00 : S.inS (mkV m hm i false false) <;> cases h01 : S.inS (mkV m hm i false true) <;>
    cases h10 : S.inS (mkV m hm i true false) <;> cases h11 : S.inS (mkV m hm i true true) <;>
    simp_all
  rcases ha_ex with ⟨a, ha0, ha1⟩
  rcases (S.inS_iff _).mp ha0 with ⟨p0, hp0⟩
  rcases (S.inS_iff _).mp ha1 with ⟨q0, hq0⟩
  have hcyc_pq : SimpleGraph.cycAdj k p0 q0 := by
    have := (S.adj_iff p0 q0).mp (by
      rw [hp0, hq0]
      exact (adj_mkV_iff hm _ _ _ _ _ _).mpr (Or.inl ⟨rfl, rfl, rfl⟩))
    simpa using this
  let fwd : Bool := decide ((q0.val + 1) % k = p0.val)
  let P : Nat → Fin k := fun s =>
    if fwd then ⟨(p0.val + s) % k, Nat.mod_lt _ (by omega)⟩
    else ⟨(p0.val + k - s % k) % k, Nat.mod_lt _ (by omega)⟩
  let Q : Nat → Fin k := fun s =>
    if fwd then ⟨(q0.val + k - s % k) % k, Nat.mod_lt _ (by omega)⟩
    else ⟨(q0.val + s) % k, Nat.mod_lt _ (by omega)⟩
  have hP0 : P 0 = p0 := Fin.ext (by
    dsimp only [P]; by_cases hf : fwd = true <;> simp [hf, Nat.add_mod_right, Nat.mod_eq_of_lt p0.isLt])
  have hQ0 : Q 0 = q0 := Fin.ext (by
    dsimp only [Q]; by_cases hf : fwd = true <;> simp [hf, Nat.add_mod_right, Nat.mod_eq_of_lt q0.isLt])
  have hP_step : ∀ s, SimpleGraph.cycAdj k (P s) (P (s + 1)) := fun s => by
    unfold SimpleGraph.cycAdj; dsimp only [P]
    by_cases hf : fwd = true
    · simp only [hf, ↓reduceIte]; left
      rw [Nat.mod_add_mod, show p0.val + s + 1 = p0.val + (s + 1) by omega]
    · simp only [hf, Bool.false_eq_true, ↓reduceIte]; right
      rw [Nat.mod_add_mod]
      have h1 : (s + 1) % k = (s % k + 1) % k := by rw [Nat.mod_add_mod]
      have hs := Nat.mod_lt s (show 0 < k by omega)
      by_cases hlt : s % k + 1 < k
      · rw [h1, Nat.mod_eq_of_lt hlt, show p0.val + k - (s % k + 1) + 1 = p0.val + k - s % k by omega]
      · rw [h1, show s % k + 1 = k by omega, Nat.mod_self, Nat.sub_zero,
            show p0.val + k + 1 = (p0.val + 1) + k by omega, Nat.add_mod_right,
            show p0.val + k - s % k = p0.val + 1 by omega]
  have hQ_step : ∀ s, SimpleGraph.cycAdj k (Q s) (Q (s + 1)) := fun s => by
    unfold SimpleGraph.cycAdj; dsimp only [Q]
    by_cases hf : fwd = true
    · simp only [hf, ↓reduceIte]; right
      rw [Nat.mod_add_mod]
      have h1 : (s + 1) % k = (s % k + 1) % k := by rw [Nat.mod_add_mod]
      have hs := Nat.mod_lt s (show 0 < k by omega)
      by_cases hlt : s % k + 1 < k
      · rw [h1, Nat.mod_eq_of_lt hlt, show q0.val + k - (s % k + 1) + 1 = q0.val + k - s % k by omega]
      · rw [h1, show s % k + 1 = k by omega, Nat.mod_self, Nat.sub_zero,
            show q0.val + k + 1 = (q0.val + 1) + k by omega, Nat.add_mod_right,
            show q0.val + k - s % k = q0.val + 1 by omega]
    · simp only [hf, Bool.false_eq_true, ↓reduceIte]; left
      rw [Nat.mod_add_mod, show q0.val + s + 1 = q0.val + (s + 1) by omega]
  refine Classical.byContradiction fun hodd => ?_
  let L := k / 2
  have hk_eq : k = 2 * L := by omega
  have hL_ge : L ≥ 4 := by omega
  -- For all `s < L`, `P s ≠ Q s` and `P (s+1) ≠ P (s-1)` and `Q (s+1) ≠ Q (s-1)`
  have hPQ_rel : ∀ s, s ≤ L → (P s).val + (Q s).val + k - (p0.val + q0.val) = 0 ∨ True :=
    fun _ _ => Or.inr trivial
  have h_dist_pq : ∀ s1 s2 : Nat, s1 < L → s2 < L → P s1 ≠ Q s2 := by
    intro s1 s2 hs1 hs2 heq
    have hv := congrArg Fin.val heq
    have hp' := p0.isLt; have hq' := q0.isLt
    have mod_eq_imp : ∀ x y : Nat, x < 2 * k → y < 2 * k → x % k = y % k →
        x = y ∨ x = y + k ∨ y = x + k := fun x y hx hy hxy => by
      have mc : ∀ z, z < 2 * k → (z < k ∧ z % k = z) ∨ (k ≤ z ∧ z % k = z - k) := fun z hz => by
        by_cases h1 : z < k
        · left; exact ⟨h1, Nat.mod_eq_of_lt h1⟩
        · right; exact ⟨by omega, by
            rw [Nat.mod_eq_sub_mod (by omega : k ≤ z), Nat.mod_eq_of_lt (by omega)]⟩
      rcases mc x hx with ⟨_, hx2⟩ | ⟨_, hx2⟩ <;> rcases mc y hy with ⟨_, hy2⟩ | ⟨_, hy2⟩ <;> omega
    by_cases hf : fwd = true
    · have hqp : (q0.val + 1) % k = p0.val := of_decide_eq_true hf
      dsimp only [P, Q] at hv
      simp only [hf, ↓reduceIte, Nat.mod_eq_of_lt (show s2 < k by omega)] at hv
      rw [← hqp, Nat.mod_add_mod] at hv
      have : q0.val + 1 + s1 < 2 * k := by omega
      -- Rewrite `q0 + 1 + s1` mod `k` carefully (it can be `< 3 * k`)
      have hsub1 : (q0.val + 1 + s1) % k = ((q0.val + 1 + s1) % k) % k := (Nat.mod_mod _ _).symm
      have heq' : (q0.val + 1 + s1) % k = (q0.val + k - s2) % k := hv
      have hd : ((q0.val + 1 + s1) % k + k - (q0.val + k - s2) % k) % k = 0 := by
        rw [heq']
        have := Nat.mod_lt (q0.val + k - s2) (show 0 < k by omega)
        rw [show (q0.val + k - s2) % k + k - (q0.val + k - s2) % k = k by omega, Nat.mod_self]
      have d1 : q0.val + 1 + s1 = ((q0.val + 1 + s1) / k) * k + (q0.val + 1 + s1) % k := by
        rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
      have d2 : q0.val + k - s2 = ((q0.val + k - s2) / k) * k + (q0.val + k - s2) % k := by
        rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
      have m1 := Nat.mod_lt (q0.val + 1 + s1) (show 0 < k by omega)
      have m2 := Nat.mod_lt (q0.val + k - s2) (show 0 < k by omega)
      have hmul : (s1 + s2 + 1) + ((q0.val + k - s2) / k) * k =
                  (q0.val + 1 + s1) % k + k - (q0.val + k - s2) % k +
                  ((q0.val + 1 + s1) / k) * k := by omega
      have hsum_mod := congrArg (· % k) hmul
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, hd] at hsum_mod
      rw [Nat.mod_eq_of_lt (show s1 + s2 + 1 < k by omega)] at hsum_mod
      omega
    · have hnqp : (q0.val + 1) % k ≠ p0.val := of_decide_eq_false (Bool.eq_false_iff.mpr hf)
      have hpq : (p0.val + 1) % k = q0.val := hcyc_pq.resolve_right hnqp
      dsimp only [P, Q] at hv
      simp only [hf, Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt (show s1 < k by omega)] at hv
      rw [← hpq, Nat.mod_add_mod] at hv
      have hd : ((p0.val + 1 + s2) % k + k - (p0.val + k - s1) % k) % k = 0 := by
        rw [← hv]
        have := Nat.mod_lt (p0.val + k - s1) (show 0 < k by omega)
        rw [show (p0.val + k - s1) % k + k - (p0.val + k - s1) % k = k by omega, Nat.mod_self]
      have d1 : p0.val + 1 + s2 = ((p0.val + 1 + s2) / k) * k + (p0.val + 1 + s2) % k := by
        rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
      have d2 : p0.val + k - s1 = ((p0.val + k - s1) / k) * k + (p0.val + k - s1) % k := by
        rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
      have m1 := Nat.mod_lt (p0.val + 1 + s2) (show 0 < k by omega)
      have m2 := Nat.mod_lt (p0.val + k - s1) (show 0 < k by omega)
      have hmul : (s1 + s2 + 1) + ((p0.val + k - s1) / k) * k =
                  (p0.val + 1 + s2) % k + k - (p0.val + k - s1) % k +
                  ((p0.val + 1 + s2) / k) * k := by omega
      have hsum_mod := congrArg (· % k) hmul
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, hd] at hsum_mod
      rw [Nat.mod_eq_of_lt (show s1 + s2 + 1 < k by omega)] at hsum_mod
      omega
  have h_PQ_ne2 : ∀ s1 s2 : Nat, s1 < k → s2 < k → s1 ≠ s2 → P s1 ≠ P s2 ∧ Q s1 ≠ Q s2 := by
    intro s1 s2 hs1 hs2 hne
    have hp' := p0.isLt; have hq' := q0.isLt
    have mod_inj : ∀ base : Nat, base < k → ∀ a b : Nat, a < k → b < k →
        ((base + a) % k = (base + b) % k → a = b) ∧
        ((base + k - a) % k = (base + k - b) % k → a = b) := fun base hb a b ha hb' => by
      have mc : ∀ z, z < 2 * k → (z < k ∧ z % k = z) ∨ (k ≤ z ∧ z % k = z - k) := fun z hz => by
        by_cases h1 : z < k
        · left; exact ⟨h1, Nat.mod_eq_of_lt h1⟩
        · right; exact ⟨by omega, by
            rw [Nat.mod_eq_sub_mod (by omega : k ≤ z), Nat.mod_eq_of_lt (by omega)]⟩
      exact ⟨fun h => by rcases mc (base + a) (by omega) with ⟨_, h1⟩ | ⟨_, h1⟩ <;>
                        rcases mc (base + b) (by omega) with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega,
             fun h => by rcases mc (base + k - a) (by omega) with ⟨_, h1⟩ | ⟨_, h1⟩ <;>
                        rcases mc (base + k - b) (by omega) with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega⟩
    by_cases hf : fwd = true
    · exact ⟨fun h => hne ((mod_inj p0.val hp' s1 s2 hs1 hs2).1 (by
                have := congrArg Fin.val h; simpa [P, hf] using this)),
             fun h => hne ((mod_inj q0.val hq' s1 s2 hs1 hs2).2 (by
                have := congrArg Fin.val h
                simpa [Q, hf, Nat.mod_eq_of_lt hs1, Nat.mod_eq_of_lt hs2] using this))⟩
    · exact ⟨fun h => hne ((mod_inj p0.val hp' s1 s2 hs1 hs2).2 (by
                have := congrArg Fin.val h
                simpa [P, hf, Nat.mod_eq_of_lt hs1, Nat.mod_eq_of_lt hs2] using this)),
             fun h => hne ((mod_inj q0.val hq' s1 s2 hs1 hs2).1 (by
                have := congrArg Fin.val h; simpa [Q, hf] using this))⟩
  have hPQ_coll : P L = Q (L - 1) := by
    apply Fin.ext
    have hp' := p0.isLt; have hq' := q0.isLt
    by_cases hf : fwd = true
    · have hqp : (q0.val + 1) % k = p0.val := of_decide_eq_true hf
      dsimp only [P, Q]; simp only [hf, ↓reduceIte, Nat.mod_eq_of_lt (show L - 1 < k by omega)]
      rw [← hqp, Nat.mod_add_mod]
      have heq : q0.val + 1 + L = (q0.val + k - (L - 1)) := by omega
      rw [heq]
    · have hnqp : (q0.val + 1) % k ≠ p0.val := of_decide_eq_false (Bool.eq_false_iff.mpr hf)
      have hpq : (p0.val + 1) % k = q0.val := hcyc_pq.resolve_right hnqp
      dsimp only [P, Q]; simp only [hf, Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt (show L < k by omega)]
      rw [← hpq, Nat.mod_add_mod]
      have heq : p0.val + 1 + (L - 1) = p0.val + L := by omega
      have h2 : p0.val + L + L = p0.val + k := by omega
      have : p0.val + k - L = p0.val + L := by omega
      rw [heq, this]
  -- Core step lemma: given `P s, Q s ∈ B_{i+s}` (and `P (s-1), Q (s-1) ∈ B_{i+s-1}` if `s ≥ 1`),
  -- prove `P (s+1) ∈ B_{i+s+1}`!
  have h_step_track : ∀ (s : Nat), s < L →
      ∀ (R R' : Nat → Fin k),
        (∀ r, SimpleGraph.cycAdj k (R r) (R (r + 1))) →
        (∀ r, SimpleGraph.cycAdj k (R' r) (R' (r + 1))) →
        (R 0 = p0 ∧ R' 0 = q0 ∨ R 0 = q0 ∧ R' 0 = p0) →
        (R 1 ≠ R' 0) →
        (∀ r, r ≤ s → (S.f (R r)).1.val = (i + r) % m ∧ (S.f (R' r)).1.val = (i + r) % m) →
        (∀ r1 r2, r1 < L → r2 < L → R r1 ≠ R' r2) →
        (∀ r1 r2, r1 < k → r2 < k → r1 ≠ r2 → R r1 ≠ R r2) →
        (S.f (R (s + 1))).1.val = (i + s + 1) % m := by
    intro s hsL R R' hRstep hR'step h0 hcross hprev_all hdisj hRinj
    have hRs := (hprev_all s (Nat.le_refl s)).1
    have hadj : (Gm m hm).adj (S.f (R s)) (S.f (R (s + 1))) :=
      (S.adj_iff _ _).mpr (by simpa using hRstep s)
    rcases hv0 : S.f (R s) with ⟨bi, ai, bi'⟩
    rcases hv1 : S.f (R (s + 1)) with ⟨bj, aj, bj'⟩
    rw [hv0] at hRs; dsimp only at hRs
    rw [hv0, hv1] at hadj
    rcases hadj with ⟨hbj, haj, hbj'⟩ | ⟨hbj, _⟩ | ⟨hbi, hbj'⟩
    · -- Matching edge in `B_{i+s}`: impossible!
      exfalso
      by_cases hs0 : s = 0
      · subst hs0
        rcases h0 with ⟨hr0, hr'0⟩ | ⟨hr0, hr'0⟩
        · have heq : S.f (R 1) = S.f (R' 0) := by
            rw [hv1, hr'0, hq0]
            rw [hr0, hp0] at hv0
            have ha_eq : ai = a := (congrArg (fun x => x.2.1) hv0).symm
            have hb_eq : bi' = false := (congrArg (fun x => x.2.2) hv0).symm
            apply Prod.ext
            · apply Fin.ext; dsimp only [mkV]; rw [congrArg Fin.val hbj, hRs]
              simp [Nat.add_zero]
            · apply Prod.ext
              · exact haj.trans ha_eq
              · exact hbj'.trans (by rw [hb_eq]; rfl)
          exact hcross (S.inj _ _ heq)
        · have heq : S.f (R 1) = S.f (R' 0) := by
            rw [hv1, hr'0, hp0]
            rw [hr0, hq0] at hv0
            have ha_eq : ai = a := (congrArg (fun x => x.2.1) hv0).symm
            have hb_eq : bi' = true := (congrArg (fun x => x.2.2) hv0).symm
            apply Prod.ext
            · apply Fin.ext; dsimp only [mkV]; rw [congrArg Fin.val hbj, hRs]
              simp [Nat.add_zero]
            · apply Prod.ext
              · exact haj.trans ha_eq
              · exact hbj'.trans (by rw [hb_eq]; rfl)
          exact hcross (S.inj _ _ heq)
      · have hprev_bi : (S.f (R (s - 1))).1.val = (i + s - 1) % m := by
          rw [(hprev_all (s - 1) (by omega)).1]; congr 1; omega
        have hadj_prev : (Gm m hm).adj (S.f (R (s - 1))) (S.f (R s)) :=
          (S.adj_iff _ _).mpr (by
            have := hRstep (s - 1)
            rwa [show s - 1 + 1 = s by omega] at this)
        rcases hvp : S.f (R (s - 1)) with ⟨bp, ap, bp'⟩
        rw [hvp] at hprev_bi; dsimp only at hprev_bi
        rw [hvp, hv0] at hadj_prev
        have hmod_sub_m : ∀ x : Nat, (x % m + m - 1) % m = (x + m - 1) % m := fun x => by
          have hx := Nat.mod_lt x (show 0 < m by omega)
          have hdm : x = (x / m) * m + x % m := by rw [Nat.mul_comm]; exact (Nat.div_add_mod x m).symm
          have heq : x + m - 1 = (x % m + m - 1) + (x / m) * m := by omega
          rw [heq, Nat.add_mul_mod_self_right]
        have hbp_b : bp' = ai := by
          have hne_p : (i + s - 1) % m ≠ (i + s) % m := by
            intro h
            exact (nextI_ne_self hm ⟨(i + s - 1) % m, Nat.mod_lt _ (by omega)⟩)
              (Fin.ext (by simp only [nextI, Nat.mod_add_mod, show i + s - 1 + 1 = i + s by omega]; exact h.symm))
          have hne_n : (i + s - 1) % m ≠ (i + s + 1) % m := by
            intro h
            apply nextI_ne_prevI hm ⟨(i + s) % m, Nat.mod_lt _ (by omega)⟩
            apply Fin.ext
            simp only [nextI, prevI, Nat.mod_add_mod, hmod_sub_m,
              show i + s + m - 1 = (i + s - 1) + m by omega, Nat.add_mod_right]
            exact h.symm
          rcases hadj_prev with ⟨h1, _, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
          · exact (hne_p (by rw [← hprev_bi, ← hRs]; exact (congrArg Fin.val h1).symm)).elim
          · exact h2
          · exfalso; apply hne_n
            have := congrArg Fin.val h1; simp only [nextI] at this
            rw [hprev_bi, hRs, Nat.mod_add_mod] at this
            exact this
        have h_in0 : S.inS (mkV m hm (i + s) ai bi') = true :=
          (S.inS_iff _).mpr ⟨R s, by rw [hv0]; exact Prod.ext (Fin.ext hRs) rfl⟩
        have h_in1 : S.inS (mkV m hm (i + s) ai (!bi')) = true :=
          (S.inS_iff _).mpr ⟨R (s + 1), by
            rw [hv1]
            exact Prod.ext (Fin.ext (by dsimp only [mkV]; rw [congrArg Fin.val hbj, hRs]))
              (Prod.ext haj hbj')⟩
        have h_a0 : S.inS (mkV m hm (i + s) ai false) = true := by
          cases bi'
          · exact h_in0
          · exact h_in1
        have h_a1 : S.inS (mkV m hm (i + s) ai true) = true := by
          cases bi'
          · exact h_in1
          · exact h_in0
        have hno := S.match_blocks_prev (i + s) ai h_a0 h_a1 ap
        have h_in_p : S.inS (mkV m hm (i + s + m - 1) ap ai) = true :=
          (S.inS_iff _).mpr ⟨R (s - 1), by
            rw [hvp, hbp_b]
            exact Prod.ext (Fin.ext (by
              change bp.val = (i + s + m - 1) % m
              rw [hprev_bi, show i + s + m - 1 = (i + s - 1) + m by omega, Nat.add_mod_right])) rfl⟩
        rw [hno] at h_in_p; exact Bool.false_ne_true h_in_p
    · -- Forward cross edge: `bj = nextI bi`!
      have := congrArg Fin.val hbj; simp only [nextI] at this; rw [this, hRs, Nat.mod_add_mod]
    · -- Backward cross edge: `bj = prevI bi`!
      exfalso
      have hmod_sub_m : ∀ x : Nat, (x % m + m - 1) % m = (x + m - 1) % m := fun x => by
        have hx := Nat.mod_lt x (show 0 < m by omega)
        have hdm : x = (x / m) * m + x % m := by rw [Nat.mul_comm]; exact (Nat.div_add_mod x m).symm
        have heq : x + m - 1 = (x % m + m - 1) + (x / m) * m := by omega
        rw [heq, Nat.add_mul_mod_self_right]
      have hbj_val : bj.val = (i + s + m - 1) % m := by
        have := congrArg (prevI hm) hbi; rw [prevI_nextI hm] at this
        have := congrArg Fin.val this.symm; simp only [prevI] at this
        rw [this, hRs, hmod_sub_m]
      by_cases hs0 : s = 0
      · subst hs0
        have hno := S.match_blocks_prev i a ha0 ha1 aj
        have h_a : ai = a := by
          rcases h0 with ⟨hr0, _⟩ | ⟨hr0, _⟩
          · rw [hr0, hp0] at hv0; exact (congrArg (fun x => x.2.1) hv0).symm
          · rw [hr0, hq0] at hv0; exact (congrArg (fun x => x.2.1) hv0).symm
        have h_in1 : S.inS (mkV m hm (i + m - 1) aj a) = true :=
          (S.inS_iff _).mpr ⟨R 1, by
            rw [hv1]
            exact Prod.ext (Fin.ext (by dsimp only [mkV]; exact hbj_val))
              (Prod.ext rfl (hbj'.trans h_a))⟩
        rw [hno] at h_in1; exact Bool.false_ne_true h_in1
      · -- `s ≥ 1`: connection `j = i + s - 1` has THREE distinct edges
        let j := i + s - 1
        have hj_next : (j + 1) % m = (i + s) % m := by congr 1; omega
        have hj_eq : (i + s + m - 1) % m = j % m := by
          rw [show i + s + m - 1 = j + m by omega, Nat.add_mod_right]
        have h_edge_fwd : ∀ (u v : GmV m),
            u.1.val = j % m → v.1.val = (j + 1) % m → (Gm m hm).adj u v → u.2.2 = v.2.1 := by
          intro ⟨bu, au, bu'⟩ ⟨bv, av, bv'⟩ hu hv h
          dsimp only at hu hv ⊢
          have hne_j : j % m ≠ (j + 1) % m := by
            intro heq
            exact (nextI_ne_self hm ⟨j % m, Nat.mod_lt _ (by omega)⟩)
              (Fin.ext (by simp only [nextI, Nat.mod_add_mod]; exact heq.symm))
          have hne_j2 : j % m ≠ (j + 2) % m := by
            intro heq
            apply nextI_ne_prevI hm ⟨(j + 1) % m, Nat.mod_lt _ (by omega)⟩
            apply Fin.ext
            simp only [nextI, prevI, Nat.mod_add_mod, hmod_sub_m,
              show j + 1 + m - 1 = j + m by omega, Nat.add_mod_right]
            exact heq.symm
          rcases h with ⟨h1, _, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
          · exact (hne_j (by rw [← hu, ← hv]; exact (congrArg Fin.val h1).symm)).elim
          · exact h2
          · exfalso; apply hne_j2
            have := congrArg Fin.val h1; simp only [nextI] at this
            rw [hu, hv, Nat.mod_add_mod] at this
            exact this
        have hj_eq2 : i + (s - 1) = j := by omega
        have hRm1_b : (S.f (R (s - 1))).1.val = j % m := by
          rw [(hprev_all (s - 1) (by omega)).1, hj_eq2]
        have hQsm1_b : (S.f (R' (s - 1))).1.val = j % m := by
          rw [(hprev_all (s - 1) (by omega)).2, hj_eq2]
        have hQs_b : (S.f (R' s)).1.val = (j + 1) % m := by
          rw [(hprev_all s (Nat.le_refl s)).2, hj_next]
        have h_e1 : (Gm m hm).adj (S.f (R (s - 1))) (S.f (R s)) :=
          (S.adj_iff _ _).mpr (by have := hRstep (s - 1); rwa [show s - 1 + 1 = s by omega] at this)
        have h_e3_adj : (Gm m hm).adj (S.f (R' (s - 1))) (S.f (R' s)) :=
          (S.adj_iff _ _).mpr (by have := hR'step (s - 1); rwa [show s - 1 + 1 = s by omega] at this)
        have h_c3 := S.cCnt_ge_three_of_distinct j
          ((S.inS_iff _).mpr ⟨R (s - 1), rfl⟩) ((S.inS_iff _).mpr ⟨R s, rfl⟩)
          ((S.inS_iff _).mpr ⟨R (s + 1), rfl⟩) ((S.inS_iff _).mpr ⟨R s, rfl⟩)
          ((S.inS_iff _).mpr ⟨R' (s - 1), rfl⟩) ((S.inS_iff _).mpr ⟨R' s, rfl⟩)
          ⟨hRm1_b, by rw [hj_next, hv0]; exact hRs, h_edge_fwd _ _ hRm1_b (by rw [hj_next, hv0]; exact hRs) h_e1⟩
          ⟨by rw [hv1]; exact hbj_val.trans hj_eq, by rw [hj_next, hv0]; exact hRs,
            by rw [hv1, hv0]; exact hbj'⟩
          ⟨hQsm1_b, hQs_b, h_edge_fwd _ _ hQsm1_b hQs_b h_e3_adj⟩
          (Or.inl (fun heq => hRinj (s - 1) (s + 1) (by omega) (by omega) (by omega) (S.inj _ _ heq)))
          (Or.inr (fun heq => hdisj s s (by omega) (by omega) (S.inj _ _ heq)))
          (Or.inr (fun heq => hdisj s s (by omega) (by omega) (S.inj _ _ heq)))
        rcases heven j with hc0 | hc2 <;> omega
  have htrack : ∀ s : Nat, s ≤ L → ∀ r, r ≤ s →
      (S.f (P r)).1.val = (i + r) % m ∧ (S.f (Q r)).1.val = (i + r) % m := by
    intro s
    induction s with
    | zero =>
      intro _ r hr
      have hr0 : r = 0 := by omega
      subst hr0; rw [hP0, hQ0, hp0, hq0]; exact ⟨rfl, rfl⟩
    | succ s ih =>
      intro hsL r hr
      by_cases hle : r ≤ s
      · exact ih (by omega) r hle
      · have hreq : r = s + 1 := by omega
        subst hreq
        have hprev := ih (by omega)
        have hP_next := h_step_track s (by omega) P Q hP_step hQ_step (Or.inl ⟨hP0, hQ0⟩)
          (h_dist_pq 1 0 (by omega) (by omega))
          hprev h_dist_pq (fun a b ha hb hne => (h_PQ_ne2 a b ha hb hne).1)
        have hQ_next := h_step_track s (by omega) Q P hQ_step hP_step (Or.inr ⟨hQ0, hP0⟩)
          (h_dist_pq 0 1 (by omega) (by omega)).symm
          (fun u hu => (hprev u hu).symm)
          (fun r1 r2 h1 h2 => (h_dist_pq r2 r1 h2 h1).symm)
          (fun a b ha hb hne => (h_PQ_ne2 a b ha hb hne).2)
        exact ⟨hP_next, hQ_next⟩
  have hL := htrack L (Nat.le_refl L) L (Nat.le_refl L)
  have hL1 := htrack L (Nat.le_refl L) (L - 1) (by omega)
  have heq_blk : (i + L) % m = (i + (L - 1)) % m := by
    rw [← hL.1, hPQ_coll, hL1.2]
  exact (nextI_ne_self hm ⟨(i + (L - 1)) % m, Nat.mod_lt _ (by omega)⟩)
    (Fin.ext (by
      simp only [nextI, Nat.mod_add_mod, show i + (L - 1) + 1 = i + L by omega]
      exact heq_blk))

/-- Elementary well-ordering helper (zero Mathlib replacement for `Nat.find`). -/
private theorem exists_first_nat (p : Nat → Bool) (h : ∃ n, p n = true) :
    ∃ d, p d = true ∧ ∀ k, k < d → p k = false := by
  have hgo : ∀ (N : Nat), p N = true → ∃ d, p d = true ∧ ∀ k, k < d → p k = false := by
    intro N
    induction N using Nat.strongRecOn with
    | ind N ih =>
      intro hN
      by_cases hprev : ∃ k, k < N ∧ p k = true
      · rcases hprev with ⟨k, hk, hpk⟩
        exact ih k hk hpk
      · refine ⟨N, hN, fun k hk => ?_⟩
        cases hc : p k
        · rfl
        · exact (hprev ⟨k, hk, hc⟩).elim
  rcases h with ⟨n, hn⟩
  exact hgo n hn

/-! ### Lemma 3.3 and Proposition 3.4 (`⇒` and `⇐`) -/

/-- Helper: cyclic indicator bound — if a predicate `p` on `Fin m` has pairwise cyclic
    distance `≥ 3` (`p i → ¬p (i+1) ∧ ¬p (i+2)`), then `3 * countRange m p ≤ m`. -/
theorem three_mul_countRange_le_of_gap3 {m : Nat} (hm : m ≥ 3) (p : Nat → Bool)
    (hp_mod : ∀ i, p (i % m) = p i)
    (hgap1 : ∀ i, p i = true → p (i + 1) = false)
    (hgap2 : ∀ i, p i = true → p (i + 2) = false) :
    3 * countRange m p ≤ m := by
  let g : Nat → Nat := fun i =>
    (if p i then 1 else 0) +
    (if p ((i + m - 1) % m) then 1 else 0) +
    (if p ((i + m - 2) % m) then 1 else 0)
  have hle_one : ∀ i, i < m → g i ≤ 1 := fun i _ => by
    dsimp only [g]
    have hstep1 : ∀ x, p ((x + m - 1) % m) = true → p x = false := fun x h => by
      have := hgap1 ((x + m - 1) % m) h
      rwa [← hp_mod, Nat.mod_add_mod, show x + m - 1 + 1 = x + m by omega, Nat.add_mod_right, hp_mod] at this
    have hstep2 : ∀ x, p ((x + m - 2) % m) = true → p x = false := fun x h => by
      have := hgap2 ((x + m - 2) % m) h
      rwa [← hp_mod, Nat.mod_add_mod, show x + m - 2 + 2 = x + m by omega, Nat.add_mod_right, hp_mod] at this
    have hstep12 : p ((i + m - 2) % m) = true → p ((i + m - 1) % m) = false := fun h => by
      have := hgap1 ((i + m - 2) % m) h
      rw [← hp_mod, Nat.mod_add_mod, show i + m - 2 + 1 = i + m - 1 by omega] at this
      exact this
    cases h0 : p i <;> cases h1 : p ((i + m - 1) % m) <;> cases h2 : p ((i + m - 2) % m)
    · simp [h0, h1, h2]
    · simp [h0, h1, h2]
    · simp [h0, h1, h2]
    · have := hstep12 h2; rw [h1] at this; exact absurd this (by decide)
    · simp [h0, h1, h2]
    · have := hstep2 i h2; rw [h0] at this; exact absurd this (by decide)
    · have := hstep1 i h1; rw [h0] at this; exact absurd this (by decide)
    · have := hstep1 i h1; rw [h0] at this; exact absurd this (by decide)
  have hsum_le : sumRange m g ≤ m := by
    calc sumRange m g ≤ sumRange m (fun _ => 1) := sumRange_le hle_one
      _ = m := by rw [sumRange_const, Nat.mul_one]
  have hshift1 : sumRange m (fun i => if p ((i + m - 1) % m) then 1 else 0) = countRange m p := by
    have := sumRange_shift_mod m (by omega) (fun i => if p i then 1 else 0)
    have h_rhs : sumRange m (fun i => if p (i % m) then 1 else 0) = countRange m p :=
      sumRange_congr fun i _ => by rw [hp_mod]
    rw [h_rhs] at this; exact this
  have hshift2 : sumRange m (fun i => if p ((i + m - 2) % m) then 1 else 0) = countRange m p := by
    have h_eq : sumRange m (fun i => if p ((i + m - 2) % m) then 1 else 0) =
                sumRange m (fun i => if p (((i + m - 1) % m + m - 1) % m) then 1 else 0) :=
      sumRange_congr fun i _ => by
        congr 1; congr 1
        have hi := Nat.mod_lt (i + m - 1) (show 0 < m by omega)
        have hdm : i + m - 1 = ((i + m - 1) / m) * m + (i + m - 1) % m := by
          rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
        have heq : (i + m - 2) + m = ((i + m - 1) % m + m - 1) + ((i + m - 1) / m) * m := by omega
        have := congrArg (· % m) heq
        rw [Nat.add_mod_right, Nat.add_mul_mod_self_right] at this
        exact congrArg p this
    rw [h_eq]
    have hsh := sumRange_shift_mod m (by omega) (fun j => if p ((j + m - 1) % m) then 1 else 0)
    have h_mod : sumRange m (fun i => if p ((i % m + m - 1) % m) then 1 else 0) =
                 sumRange m (fun i => if p ((i + m - 1) % m) then 1 else 0) :=
      sumRange_congr fun i _ => by
        congr 1; congr 1
        have hi := Nat.mod_lt i (show 0 < m by omega)
        have hdm : i = (i / m) * m + i % m := by rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
        have heq : i + m - 1 = (i % m + m - 1) + (i / m) * m := by omega
        have := congrArg (· % m) heq
        rw [Nat.add_mul_mod_self_right] at this
        exact congrArg p this.symm
    exact hsh.trans (h_mod.trans hshift1)
  have hsum_eq : sumRange m g = 3 * countRange m p := by
    dsimp only [g]
    rw [sumRange_add, sumRange_add, hshift1, hshift2]
    change countRange m p + countRange m p + countRange m p = 3 * countRange m p
    omega
  omega

/-- Proposition 3.4 (`⇒`): Any induced even cycle `C_{2t}` (`t ≥ 4`) in `Gm m` (`m ≥ 3`)
    forces `m = t ∨ (t ≤ m ∧ m ≤ 2 * t ∧ m % 3 = (2 * t) % 3)`. -/
theorem hasInducedCycle_implies_cond {m t : Nat} (hm : m ≥ 3) (ht : t ≥ 4)
    (h : (Gm m hm).HasInducedCycle (2 * t)) :
    m = t ∨ (t ≤ m ∧ m ≤ 2 * t ∧ m % 3 = (2 * t) % 3) := by
  rcases h with ⟨f, _, hinj, hadj⟩
  let S : InducedSub m (2 * t) hm true := ⟨f, by omega, hinj, fun i j => by simpa using hadj i j⟩
  have hk7 : 2 * t ≥ 7 := by omega
  have hpar := S.cCnt_parity_const rfl
  have hcle := S.cCnt_le_three hk7
  have hmle := S.mCnt_le_one rfl hk7
  have htot := S.sum_cCnt_add_mCnt_cycle rfl
  by_cases h_ev : S.cCnt 0 % 2 = 0
  · -- Even parity: every `cCnt i ∈ {0, 2}`
    have heven : ∀ j, S.cCnt j = 0 ∨ S.cCnt j = 2 := fun j => by
      have hp := hpar j 0; have hc := hcle j; omega
    -- Lemma 3.3: no `cCnt j = 0` is possible!
    have hno_zero : ∀ j, S.cCnt j = 2 := fun j => by
      rcases heven j with hz | h2
      · exfalso
        -- Some block must have `cCnt = 2` (else `∑ cCnt = 0` and every `mCnt = 0`, contradicting `∑ = 2t`)
        have hex_pos : ∃ i, S.cCnt i = 2 := Classical.byContradiction fun hnone => by
          have hall0 : ∀ i, S.cCnt i = 0 := fun i =>
            (heven i).resolve_right (fun h2' => hnone ⟨i, h2'⟩)
          have hcm0 : ∀ i, S.mCnt i = 0 := fun i => by
            by_cases hm1 : 1 ≤ S.mCnt i
            · have := S.cCnt_ge_two_of_mCnt_pos rfl i hm1; rw [hall0 i] at this; omega
            · omega
          have : sumRange m S.cCnt + sumRange m S.mCnt = 0 := by
            rw [sumRange_zero_of_all (fun i _ => hall0 i),
                sumRange_zero_of_all (fun i _ => hcm0 i)]
          omega
        -- Find first `d ≥ 1` with `cCnt (j + d) = 2`!
        have hex_d : ∃ d, S.cCnt (j + d) = 2 := by
          rcases hex_pos with ⟨i, hi⟩
          refine ⟨(i + m - j % m) % m, ?_⟩
          have : (j + (i + m - j % m) % m) % m = i % m := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have hj := Nat.mod_lt j (show 0 < m by omega)
            have hdm : j = (j / m) * m + j % m := by rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
            have : j + (i + m - j % m) = (i + m) + (j / m) * m := by omega
            rw [this, Nat.add_mul_mod_self_right, Nat.add_mod_right]
          rw [← S.cCnt_mod, this, S.cCnt_mod]; exact hi
        rcases exists_first_nat (fun d => decide (S.cCnt (j + d) = 2))
          (by rcases hex_d with ⟨d, hd⟩; exact ⟨d, decide_eq_true hd⟩) with ⟨d, hd_spec_b, hd_min⟩
        have hd_spec : S.cCnt (j + d) = 2 := of_decide_eq_true hd_spec_b
        have hd_pos : 1 ≤ d := by
          by_cases hd0 : d = 0
          · rw [hd0, Nat.add_zero] at hd_spec; rw [hz] at hd_spec; omega
          · omega
        let i := j + d
        have hprev0 : S.cCnt (i + m - 1) = 0 := by
          have hlt := of_decide_eq_false (hd_min (d - 1) (by omega))
          have h_eq : (i + m - 1) % m = (j + (d - 1)) % m := by
            rw [show i + m - 1 = (j + (d - 1)) + m by omega, Nat.add_mod_right]
          rw [← S.cCnt_mod, h_eq, S.cCnt_mod]
          exact (heven _).resolve_right hlt
        have hb_eq := S.block_handshake_cycle rfl i
        rw [hprev0, hd_spec] at hb_eq
        -- If `mCnt i = 0`, `bCnt i = 1`, forcing a triangle with `B_{i+1}`!
        have hmi_pos : S.mCnt i = 1 := by
          have hml := hmle i
          by_cases hm0 : S.mCnt i = 0
          · exfalso
            have hb1 : S.bCnt i = 1 := by omega
            have hv_ex : ∃ a b : Bool, S.inS (mkV m hm i a b) = true := by
              unfold InducedSub.bCnt at hb1
              cases hA : S.inS (mkV m hm i false false) <;> cases hB : S.inS (mkV m hm i false true) <;>
              cases hC : S.inS (mkV m hm i true false) <;> cases hD : S.inS (mkV m hm i true true) <;>
              simp [hA, hB, hC, hD] at hb1 ⊢
            rcases hv_ex with ⟨a, b, hab⟩
            have hno_m : S.inS (mkV m hm i a (!b)) = false := by
              cases hc : S.inS (mkV m hm i a (!b))
              · rfl
              · exfalso
                have : 1 ≤ S.mCnt i := by
                  unfold InducedSub.mCnt; cases a <;> cases b <;> simp_all
                omega
            have hno_p : ∀ c : Bool, S.inS (mkV m hm (i + m - 1) c a) = false := fun c => by
              cases hc : S.inS (mkV m hm (i + m - 1) c a)
              · rfl
              · exfalso
                have : 1 ≤ S.cCnt (i + m - 1) := by
                  unfold InducedSub.cCnt InducedSub.hCnt
                  have hstep : (i + m - 1 + 1) % m = i % m := by
                    rw [show i + m - 1 + 1 = i + m by omega, Nat.add_mod_right]
                  have hmk : mkV m hm (i + m - 1 + 1) a b = mkV m hm i a b :=
                    (mkV_eq_iff hm _ _ _ _ _ _).mpr ⟨hstep, rfl, rfl⟩
                  cases a <;> cases b <;> cases c <;> simp_all [hmk] <;> omega
                omega
            have hdeg := S.deg_mkV_eq_two rfl i a b hab
            rw [hno_m, hno_p false, hno_p true] at hdeg
            have hn0 : S.inS (mkV m hm (i + 1) b false) = true := by
              cases hA : S.inS (mkV m hm (i + 1) b false) <;> cases hB : S.inS (mkV m hm (i + 1) b true) <;>
                simp_all
            have hn1 : S.inS (mkV m hm (i + 1) b true) = true := by
              cases hA : S.inS (mkV m hm (i + 1) b false) <;> cases hB : S.inS (mkV m hm (i + 1) b true) <;>
                simp_all
            exact S.no_triangle_inS hab hn0 hn1
              ((adj_mkV_iff hm _ _ _ _ _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
              ((adj_mkV_iff hm _ _ _ _ _ _).mpr (Or.inl ⟨rfl, rfl, rfl⟩))
              ((adj_mkV_iff hm _ _ _ _ _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
          · omega
        have := odd_of_match_even_c S hk7 heven i hmi_pos
        omega
      · exact h2
    -- Case 1: All `cCnt i = 2`!
    have hm_all0 : ∀ i, S.mCnt i = 0 := fun i => by
      by_cases hm1 : S.mCnt i = 1
      · have := odd_of_match_even_c S hk7 (fun j => Or.inr (hno_zero j)) i hm1; omega
      · have := hmle i; omega
    have hsum_c : sumRange m S.cCnt = 2 * m := by
      rw [sumRange_congr (fun i _ => hno_zero i), sumRange_const, Nat.mul_comm]
    have hsum_m : sumRange m S.mCnt = 0 := sumRange_zero_of_all (fun i _ => hm_all0 i)
    left; omega
  · -- Case 2: Odd parity — every `cCnt i ∈ {1, 3}`!
    have hodd : ∀ j, S.cCnt j = 1 ∨ S.cCnt j = 3 := fun j => by
      have hp := hpar j 0; have hc := hcle j; omega
    -- Claim 1: `mCnt i = 1 ↔ cCnt i = 3`
    have hm_iff_c3 : ∀ i, S.mCnt i = 1 ↔ S.cCnt i = 3 := fun i => by
      constructor
      · intro h1
        have := S.cCnt_ge_two_of_mCnt_pos rfl i (by omega)
        rcases hodd i with hc1 | hc3 <;> omega
      · intro hc3
        have hh0 := S.hCnt_le_two i false
        have hh1 := S.hCnt_le_two i true
        have h_one_two : ∃ b : Bool, S.hCnt i b = 2 ∧ S.hCnt i (!b) = 1 := by
          unfold InducedSub.cCnt at hc3
          by_cases h0 : S.hCnt i false = 2
          · exact ⟨false, h0, by change S.hCnt i true = 1; omega⟩
          · exact ⟨true, by omega, by change S.hCnt i false = 1; omega⟩
        rcases h_one_two with ⟨b, hb2, hnb1⟩
        rcases (S.hCnt_eq_two_iff i b).mp hb2 with ⟨u0, u1, _⟩
        have ha_ex : ∃ a : Bool, S.inS (mkV m hm i a (!b)) = true := by
          unfold InducedSub.hCnt at hnb1
          cases hA : S.inS (mkV m hm i false (!b)) <;> cases hB : S.inS (mkV m hm i true (!b))
          · simp [hA, hB] at hnb1
          · exact ⟨true, hB⟩
          · exact ⟨false, hA⟩
          · exact ⟨false, hA⟩
        rcases ha_ex with ⟨a, ha⟩
        have hge : 1 ≤ S.mCnt i := by
          unfold InducedSub.mCnt
          cases a <;> cases b <;> simp_all
        have := hmle i; omega
    -- Claim 2: No two consecutive `cCnt i = 3`
    have hgap1 : ∀ i, decide (S.cCnt i = 3) = true → decide (S.cCnt (i + 1) = 3) = false := by
      intro i hi
      cases h1 : decide (S.cCnt (i + 1) = 3)
      · rfl
      · exfalso
        have hc0 : S.cCnt i = 3 := of_decide_eq_true hi
        have hc1 : S.cCnt (i + 1) = 3 := of_decide_eq_true h1
        have hm1 : S.mCnt (i + 1) = 1 := (hm_iff_c3 (i + 1)).mpr hc1
        have hb := S.block_handshake_cycle rfl (i + 1)
        have hprev : S.cCnt (i + 1 + m - 1) = 3 := by
          rw [← S.cCnt_mod (i + 1 + m - 1), show i + 1 + m - 1 = i + m by omega,
              Nat.add_mod_right, S.cCnt_mod]; exact hc0
        rw [hprev, hc1, hm1] at hb
        have hb4 : S.bCnt (i + 1) = 4 := by omega
        have hm2 : S.mCnt (i + 1) = 2 := by
          unfold InducedSub.bCnt at hb4; unfold InducedSub.mCnt
          cases hA : S.inS (mkV m hm (i + 1) false false) <;> cases hB : S.inS (mkV m hm (i + 1) false true) <;>
          cases hC : S.inS (mkV m hm (i + 1) true false) <;> cases hD : S.inS (mkV m hm (i + 1) true true) <;>
          simp [hA, hB, hC, hD] at hb4 ⊢
        omega
    -- Claim 3: No gap-2 `cCnt i = 3` and `cCnt (i + 2) = 3`
    have hgap2 : ∀ i, decide (S.cCnt i = 3) = true → decide (S.cCnt (i + 2) = 3) = false := by
      intro i hi
      cases h2 : decide (S.cCnt (i + 2) = 3)
      · rfl
      · exfalso
        have hc0 : S.cCnt i = 3 := of_decide_eq_true hi
        have hc2 : S.cCnt (i + 2) = 3 := of_decide_eq_true h2
        -- From `cCnt i = 3`: get `x = (i+1)^{b, d} ∈ S` adjacent to both `i^{0,b}` and `i^{1,b}`!
        have hh0 := S.hCnt_le_two i false; have hh1 := S.hCnt_le_two i true
        have hb_ex : ∃ b : Bool, S.hCnt i b = 2 := by
          unfold InducedSub.cCnt at hc0
          by_cases h0 : S.hCnt i false = 2
          · exact ⟨false, h0⟩
          · exact ⟨true, by omega⟩
        rcases hb_ex with ⟨b, hb2⟩
        rcases (S.hCnt_eq_two_iff i b).mp hb2 with ⟨u0, u1, hd_ex⟩
        have hd_in : ∃ d : Bool, S.inS (mkV m hm (i + 1) b d) = true := by
          rcases hd_ex with ⟨h, _⟩ | ⟨_, h⟩
          · exact ⟨false, h⟩
          · exact ⟨true, h⟩
        rcases hd_in with ⟨d, hxd⟩
        -- From `cCnt (i + 2) = 3`: `B_{i+2}` contains vertices covering BOTH left-bits `0` and `1`!
        have hh2_0 := S.hCnt_le_two (i + 2) false; have hh2_1 := S.hCnt_le_two (i + 2) true
        have hb2_ex : ∃ b' : Bool, S.hCnt (i + 2) b' = 2 ∧ S.hCnt (i + 2) (!b') = 1 := by
          unfold InducedSub.cCnt at hc2
          by_cases h0 : S.hCnt (i + 2) false = 2
          · exact ⟨false, h0, by change S.hCnt (i + 2) true = 1; omega⟩
          · exact ⟨true, by omega, by change S.hCnt (i + 2) false = 1; omega⟩
        rcases hb2_ex with ⟨b', hb2', hnb2'⟩
        rcases (S.hCnt_eq_two_iff (i + 2) b').mp hb2' with ⟨w0, w1, _⟩
        have ha2_ex : ∃ a' : Bool, S.inS (mkV m hm (i + 2) a' (!b')) = true := by
          unfold InducedSub.hCnt at hnb2'
          cases hA : S.inS (mkV m hm (i + 2) false (!b')) <;> cases hB : S.inS (mkV m hm (i + 2) true (!b'))
          · simp [hA, hB] at hnb2'
          · exact ⟨true, hB⟩
          · exact ⟨false, hA⟩
          · exact ⟨false, hA⟩
        rcases ha2_ex with ⟨a', hwa'⟩
        have h_cover : ∃ e : Bool, S.inS (mkV m hm (i + 2) d e) = true := by
          by_cases hd_eq : d = a'
          · exact ⟨!b', hd_eq ▸ hwa'⟩
          · cases d
            · exact ⟨b', w0⟩
            · exact ⟨b', w1⟩
        rcases h_cover with ⟨e, hwe⟩
        have hne_i : i % m ≠ (i + 2) % m := by
          intro heq
          apply nextI_ne_prevI hm ⟨(i + 1) % m, Nat.mod_lt _ (by omega)⟩
          apply Fin.ext
          have hsub : ((i + 1) % m + m - 1) % m = i % m := by
            have h1 := Nat.mod_lt (i + 1) (show 0 < m by omega)
            have hdm : i + 1 = ((i + 1) / m) * m + (i + 1) % m := by
              rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
            have h2 : i + m = ((i + 1) % m + m - 1) + ((i + 1) / m) * m := by omega
            have := congrArg (· % m) h2
            rw [Nat.add_mod_right, Nat.add_mul_mod_self_right] at this
            exact this.symm
          simp only [nextI, prevI, Nat.mod_add_mod, hsub]
          exact heq.symm
        exact S.no_three_neighbors_inS hxd u0 u1 hwe
          (fun h => Bool.false_ne_true ((mkV_eq_iff hm _ _ _ _ _ _).mp h).2.1)
          (fun h => hne_i ((mkV_eq_iff hm _ _ _ _ _ _).mp h).1)
          (fun h => hne_i ((mkV_eq_iff hm _ _ _ _ _ _).mp h).1)
          ((adj_mkV_iff hm _ _ _ _ _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
          ((adj_mkV_iff hm _ _ _ _ _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
          ((adj_mkV_iff hm _ _ _ _ _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    let r := countRange m (fun i => decide (S.cCnt i = 3))
    have h3r : 3 * r ≤ m := three_mul_countRange_le_of_gap3 hm (fun i => decide (S.cCnt i = 3))
      (fun i => by simp only [S.cCnt_mod]) hgap1 hgap2
    have hsum_c : sumRange m S.cCnt = m + 2 * r := by
      have : sumRange m S.cCnt = sumRange m (fun i => 1 + (if decide (S.cCnt i = 3) then 2 else 0)) :=
        sumRange_congr fun i _ => by rcases hodd i with h | h <;> simp [h]
      rw [this, sumRange_add, sumRange_const, Nat.mul_one]
      have h2r : sumRange m (fun i => if decide (S.cCnt i = 3) then 2 else 0) = 2 * r := by
        have hml := sumRange_mul_left m 2 (fun i => if decide (S.cCnt i = 3) then 1 else 0)
        change sumRange m (fun i => if decide (S.cCnt i = 3) then 2 else 0) =
               2 * sumRange m (fun i => if decide (S.cCnt i = 3) then 1 else 0)
        rw [← hml]; apply sumRange_congr; intro i _
        by_cases h : decide (S.cCnt i = 3) = true <;> simp [h]
      rw [h2r]
    have hsum_m : sumRange m S.mCnt = r :=
      sumRange_congr fun i _ => by
        by_cases h3 : S.cCnt i = 3
        · simp [h3, (hm_iff_c3 i).mpr h3]
        · have hm0 : S.mCnt i = 0 := by
            by_cases h1 : S.mCnt i = 1
            · exact (h3 ((hm_iff_c3 i).mp h1)).elim
            · have := hmle i; omega
          simp [h3, hm0]
    right; omega

/-! ### Proposition 3.4 (`⇐`): Explicit `C_{m + 3r}` constructor (`1 ≤ r ≤ m / 3`) -/

/-- For any `m ≥ 4` and `1 ≤ r` with `3 * r ≤ m`, `Gm m` contains an induced `C_{m + 3r}`
    using `r` copies of the 5-vertex gadget `s^{10} - (s+1)^{00} - s^{00} - s^{01} - (s+1)^{11}`
    at `s = 0, 3, ..., 3(r-1)` and `i^{11}` in all remaining blocks! -/
theorem hasInducedCycle_m_add_3r {m r : Nat} (hm : m ≥ 4) (hr : 1 ≤ r) (h3r : 3 * r ≤ m) :
    (Gm m (by omega)).HasInducedCycle (m + 3 * r) := by
  have hm3 : m ≥ 3 := by omega
  let k := m + 3 * r
  let f : Fin k → GmV m := fun p =>
    if p.val < 6 * r then
      let g := p.val / 6
      let s := 3 * g
      match p.val % 6 with
      | 0 => mkV m hm3 s true false
      | 1 => mkV m hm3 (s + 1) false false
      | 2 => mkV m hm3 s false false
      | 3 => mkV m hm3 s false true
      | 4 => mkV m hm3 (s + 1) true true
      | _ => mkV m hm3 (s + 2) true true
    else
      mkV m hm3 (p.val - 3 * r) true true
  -- Block index `blk p < m` and exact classification
  have hblk_cls : ∀ p : Fin k,
      (∃ g, g < r ∧ p.val = 6 * g     ∧ f p = mkV m hm3 (3 * g)     true false) ∨
      (∃ g, g < r ∧ p.val = 6 * g + 1 ∧ f p = mkV m hm3 (3 * g + 1) false false) ∨
      (∃ g, g < r ∧ p.val = 6 * g + 2 ∧ f p = mkV m hm3 (3 * g)     false false) ∨
      (∃ g, g < r ∧ p.val = 6 * g + 3 ∧ f p = mkV m hm3 (3 * g)     false true) ∨
      (∃ g, g < r ∧ p.val = 6 * g + 4 ∧ f p = mkV m hm3 (3 * g + 1) true true) ∨
      (∃ g, g < r ∧ p.val = 6 * g + 5 ∧ f p = mkV m hm3 (3 * g + 2) true true) ∨
      (6 * r ≤ p.val ∧ p.val < k ∧ f p = mkV m hm3 (p.val - 3 * r) true true) := fun p => by
    have hp := p.isLt; dsimp only [f]
    by_cases hlt : p.val < 6 * r
    · rw [if_pos hlt]
      let g := p.val / 6
      have hg : g < r := by omega
      have hmod : p.val % 6 < 6 := Nat.mod_lt _ (by omega)
      have hdm : p.val = 6 * g + p.val % 6 := (Nat.div_add_mod _ _).symm
      match hrem : p.val % 6 with
      | 0 => exact Or.inl ⟨g, hg, by omega, rfl⟩
      | 1 => exact Or.inr (Or.inl ⟨g, hg, by omega, rfl⟩)
      | 2 => exact Or.inr (Or.inr (Or.inl ⟨g, hg, by omega, rfl⟩))
      | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨g, hg, by omega, rfl⟩)))
      | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g, hg, by omega, rfl⟩))))
      | 5 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g, hg, by omega, rfl⟩)))))
      | n + 6 => omega
    · rw [if_neg hlt]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hp, rfl⟩)))))
  have hmod_m : ∀ a : Nat, a < m → (a + 1) % m = if a + 1 < m then a + 1 else 0 := fun a ha => by
    by_cases h : a + 1 < m
    · rw [if_pos h, Nat.mod_eq_of_lt h]
    · rw [if_neg h, show a + 1 = m by omega, Nat.mod_self]
  have hite_lt : ∀ a : Nat, a + 1 < m → (if a + 1 < m then a + 1 else 0) = a + 1 := fun _ h => if_pos h
  have hite_eq : ∀ a : Nat, a + 1 = m → (if a + 1 < m then a + 1 else 0) = 0 := fun _ h => if_neg (by omega)
  have hcyc_lt : ∀ i j : Fin k, i.val < j.val →
      (SimpleGraph.cycAdj k i j ↔ i.val + 1 = j.val ∨ (i.val = 0 ∧ j.val = k - 1)) := by
    intro i j hlt
    rw [← SimpleGraph.pathAdj_or_ends_iff_cycAdj (by omega) i j]
    unfold SimpleGraph.pathAdj; omega
  have hne_mkV : ∀ {i j : Nat} (hi : i < m) (hj : j < m) {a b c d : Bool},
      (i ≠ j ∨ a ≠ c ∨ b ≠ d) → mkV m hm3 i a b ≠ mkV m hm3 j c d := fun {_ _} hi hj {_ _ _ _} h heq => by
    have := (mkV_eq_iff hm3 _ _ _ _ _ _).mp heq
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
    rcases h with h | h | h
    · exact h this.1
    · exact h this.2.1
    · exact h this.2.2
  have hadj_mkV_nat : ∀ {i j : Nat} (hi : i < m) (hj : j < m) (a b c d : Bool),
      (Gm m hm3).adj (mkV m hm3 i a b) (mkV m hm3 j c d) ↔
        (j = i ∧ c = a ∧ d = !b) ∨
        ((if i + 1 < m then i + 1 else 0) = j ∧ b = c) ∨
        ((if j + 1 < m then j + 1 else 0) = i ∧ d = a) := by
    intro i j hi hj a b c d
    rw [adj_mkV_lt_iff hm3 hi hj, hmod_m i hi, hmod_m j hj]
    exact ⟨fun h => h.elim Or.inl (fun h => h.elim (fun ⟨h1, h2⟩ => Or.inr (Or.inl ⟨h1.symm, h2⟩))
                                                    (fun ⟨h1, h2⟩ => Or.inr (Or.inr ⟨h1.symm, h2⟩))),
           fun h => h.elim Or.inl (fun h => h.elim (fun ⟨h1, h2⟩ => Or.inr (Or.inl ⟨h1.symm, h2⟩))
                                                    (fun ⟨h1, h2⟩ => Or.inr (Or.inr ⟨h1.symm, h2⟩)))⟩
  refine ⟨f, by omega, ?_, ?_⟩
  · refine SimpleGraph.inj_of_lt fun i j hlt heq => ?_
    rcases hblk_cls i with ⟨g, hg, hi, hfi⟩ | ⟨g, hg, hi, hfi⟩ | ⟨g, hg, hi, hfi⟩ | ⟨g, hg, hi, hfi⟩ | ⟨g, hg, hi, hfi⟩ | ⟨g, hg, hi, hfi⟩ | ⟨hi1, hi2, hfi⟩ <;>
    rcases hblk_cls j with ⟨g', hg', hj, hfj⟩ | ⟨g', hg', hj, hfj⟩ | ⟨g', hg', hj, hfj⟩ | ⟨g', hg', hj, hfj⟩ | ⟨g', hg', hj, hfj⟩ | ⟨g', hg', hj, hfj⟩ | ⟨hj1, hj2, hfj⟩ <;>
    (rw [hfi, hfj] at heq; exact hne_mkV (by omega) (by omega)
      (by first | (left; omega) | (right; left; decide) | (right; right; decide)) heq)
  · refine SimpleGraph.adj_iff_of_lt SimpleGraph.cycAdj_symm
      (SimpleGraph.cycAdj_irrefl (by omega)) fun i j hlt => ?_
    rw [hcyc_lt i j hlt]
    rcases hblk_cls i with ⟨g, hg, hi, hfi⟩ | ⟨g, hg, hi, hfi⟩ | ⟨g, hg, hi, hfi⟩ | ⟨g, hg, hi, hfi⟩ | ⟨g, hg, hi, hfi⟩ | ⟨g, hg, hi, hfi⟩ | ⟨hi1, hi2, hfi⟩ <;>
    rcases hblk_cls j with ⟨g', hg', hj, hfj⟩ | ⟨g', hg', hj, hfj⟩ | ⟨g', hg', hj, hfj⟩ | ⟨g', hg', hj, hfj⟩ | ⟨g', hg', hj, hfj⟩ | ⟨g', hg', hj, hfj⟩ | ⟨hj1, hj2, hfj⟩ <;>
    (rw [hfi, hfj, hadj_mkV_nat (by omega) (by omega)]
     simp only [Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true,
       and_false, false_and, and_true, true_and, or_false, false_or, true_or, or_true]
     repeat first | rw [hite_lt _ (by omega)] | rw [hite_eq _ (by omega)]
     first
     | exact Iff.rfl
     | (constructor <;> intro h <;> (try rcases h with h | h | h) <;>
         (try rcases h with ⟨h1, h2⟩) <;> (try exact False.elim (by omega)) <;>
         first | trivial | rfl | omega | (left; omega) | (right; omega)
               | (right; left; omega) | (right; right; omega)
               | (left; exact ⟨by omega, by omega⟩)
               | (right; left; exact ⟨by omega, by omega⟩)
               | (right; right; exact ⟨by omega, by omega⟩))
     | (split <;> first
         | exact Iff.rfl
         | (constructor <;> intro h <;> (try rcases h with h | h | h) <;>
             (try rcases h with ⟨h1, h2⟩) <;> (try exact False.elim (by omega)) <;>
             first | trivial | rfl | omega | (left; omega) | (right; omega)
                   | (right; left; omega) | (right; right; omega)
                   | (left; exact ⟨by omega, by omega⟩)
                   | (right; left; exact ⟨by omega, by omega⟩)
                   | (right; right; exact ⟨by omega, by omega⟩))
         | (split <;> first
             | exact Iff.rfl
             | (constructor <;> intro h <;> (try rcases h with h | h | h) <;>
                 (try rcases h with ⟨h1, h2⟩) <;> (try exact False.elim (by omega)) <;>
                 first | trivial | rfl | omega | (left; omega) | (right; omega)
                       | (right; left; omega) | (right; right; omega)
                       | (left; exact ⟨by omega, by omega⟩)
                       | (right; left; exact ⟨by omega, by omega⟩)
                       | (right; right; exact ⟨by omega, by omega⟩)))))

/-- Proposition 3.4 (Complete iff): For all `t ≥ 4` and `m ≥ 3`,
    `Gm m` contains an induced `C_{2t}` iff `m = t ∨ (t ≤ m ∧ m ≤ 2 * t ∧ m % 3 = (2 * t) % 3)`. -/
theorem hasInducedCycle_iff {m t : Nat} (hm : m ≥ 3) (ht : t ≥ 4) :
    (Gm m hm).HasInducedCycle (2 * t) ↔
      m = t ∨ (t ≤ m ∧ m ≤ 2 * t ∧ m % 3 = (2 * t) % 3) := by
  constructor
  · exact hasInducedCycle_implies_cond hm ht
  · rintro (rfl | ⟨hlo, hhi, hmod⟩)
    · exact hasInducedCycle_two_m hm
    · by_cases heq : m = 2 * t
      · subst heq; exact hasInducedCycle_m (by omega)
      · have hr_eq : 3 * ((2 * t - m) / 3) = 2 * t - m := by omega
        let r := (2 * t - m) / 3
        have hr_pos : 1 ≤ r := by omega
        have h3r_le : 3 * r ≤ m := by omega
        have hk_eq : m + 3 * r = 2 * t := by omega
        rw [← hk_eq]
        exact hasInducedCycle_m_add_3r (by omega) hr_pos h3r_le

end IndSat.Gm
