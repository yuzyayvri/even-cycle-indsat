/-
  Compositional induced-path kit for `Gm m`.
  Builds variable-length induced paths from `runPos`, `runNeg`, `bounceUnit0`,
  `makeBounceChain0`, and `makeBounceChain1` via `IndPath`.
-/

import GmCerts

namespace IndSat.Gm

/-- A nonempty list `l` of vertices forming an induced path in `Gm m`. -/
structure IndPath (m : Nat) (hm : m ≥ 3) where
  verts : List (GmV m)
  ne_nil : verts ≠ []
  nodup : verts.Nodup
  adj_iff : ∀ (i j : Nat) (hi : i < verts.length) (hj : j < verts.length),
    (Gm m hm).adj verts[i] verts[j] ↔ i + 1 = j ∨ j + 1 = i

namespace IndPath

variable {m : Nat} {hm : m ≥ 3}

private theorem len_pos_of_ne_nil {α} {l : List α} (h : l ≠ []) : 0 < l.length := by
  cases l with | nil => exact (h rfl).elim | cons _ _ => exact Nat.succ_pos _

def head (P : IndPath m hm) : GmV m := P.verts[0]'(len_pos_of_ne_nil P.ne_nil)
def last (P : IndPath m hm) : GmV m :=
  P.verts[P.verts.length - 1]'(by have := len_pos_of_ne_nil P.ne_nil; omega)

/-- Convert an `IndPath` of length `k ≥ 3` into an induced `C_k` in `Gm m + head last`. -/
theorem to_addEdge_cycle (P : IndPath m hm) {k : Nat} (hlen : P.verts.length = k) (hk : k ≥ 3)
    {u v : GmV m} (hu : P.head = u) (hv : P.last = v) :
    ((Gm m hm).addEdge u v).HasInducedCycle k := by
  refine SimpleGraph.hasInducedCycle_addEdge_of_path
    (SimpleGraph.isInducedPath_of_list (k := k) P.verts hlen hk ?_ ?_ ?_ ?_)
  · exact hu
  · simpa [last, hlen] using hv
  · intro i j heq
    have hpw := List.pairwise_iff_getElem.mp P.nodup
    rcases Nat.lt_trichotomy i.val j.val with hlt | he | hgt
    · exact (hpw i.val j.val (by omega) (by omega) hlt heq).elim
    · exact Fin.ext he
    · exact (hpw j.val i.val (by omega) (by omega) hgt heq.symm).elim
  · intro i j
    rw [P.adj_iff i.val j.val (by omega) (by omega)]
    rfl

/-- Singleton induced path `[v]`. -/
def single (v : GmV m) : IndPath m hm where
  verts := [v]
  ne_nil := by simp
  nodup := by simp
  adj_iff := fun i j hi hj => by
    simp only [List.length_singleton] at hi hj
    have : i = 0 := by omega
    have : j = 0 := by omega
    subst_vars
    simp only [List.getElem_cons_zero]
    exact ⟨fun h => ((Gm m hm).loopless v h).elim, fun h => by omega⟩

/-- Concatenate two induced paths `P` and `Q`. -/
def append (P Q : IndPath m hm)
    (hlink : (Gm m hm).adj P.last Q.head)
    (hdisj : ∀ x ∈ P.verts, ∀ y ∈ Q.verts, x ≠ y)
    (hno_cross : ∀ x ∈ P.verts, ∀ y ∈ Q.verts,
      (Gm m hm).adj x y → x = P.last ∧ y = Q.head) :
    IndPath m hm where
  verts := P.verts ++ Q.verts
  ne_nil := by simp [P.ne_nil]
  nodup := by
    rw [List.nodup_append]
    exact ⟨P.nodup, Q.nodup, hdisj⟩
  adj_iff := by
    intro i j hi hj
    have hplen : 0 < P.verts.length := len_pos_of_ne_nil P.ne_nil
    have hqlen : 0 < Q.verts.length := len_pos_of_ne_nil Q.ne_nil
    have hgetP : ∀ a (ha : a < P.verts.length),
        (P.verts ++ Q.verts)[a]'(by simp; omega) = P.verts[a] := fun a ha =>
      List.getElem_append_left ha
    have hgetQ : ∀ a (ha : P.verts.length ≤ a) (ha' : a < P.verts.length + Q.verts.length),
        (P.verts ++ Q.verts)[a]'(by simp; omega) = Q.verts[a - P.verts.length]'(by omega) :=
      fun a ha ha' => List.getElem_append_right ha
    rw [List.length_append] at hi hj
    by_cases hip : i < P.verts.length <;> by_cases hjp : j < P.verts.length
    · rw [hgetP i hip, hgetP j hjp, P.adj_iff i j hip hjp]
    · rw [hgetP i hip, hgetQ j (by omega) hj]
      constructor
      · intro hadj
        rcases hno_cross _ (List.getElem_mem hip) _ (List.getElem_mem (by omega)) hadj with ⟨h1, h2⟩
        have hpi := List.pairwise_iff_getElem.mp P.nodup
        have hqi := List.pairwise_iff_getElem.mp Q.nodup
        have hi_last : i = P.verts.length - 1 := by
          rcases Nat.lt_trichotomy i (P.verts.length - 1) with hlt | he | hgt
          · exact (hpi i (P.verts.length - 1) hip (by omega) hlt h1).elim
          · exact he
          · omega
        have hj_head : j - P.verts.length = 0 := by
          rcases Nat.lt_trichotomy (j - P.verts.length) 0 with hlt | he | hgt
          · omega
          · exact he
          · exact (hqi 0 (j - P.verts.length) hqlen (by omega) hgt h2.symm).elim
        omega
      · intro hor
        have hi_last : i = P.verts.length - 1 := by omega
        have hj_head : j - P.verts.length = 0 := by omega
        have e1 : P.verts[i] = P.last := by simp only [last, hi_last]
        have e2 : Q.verts[j - P.verts.length]'(by omega) = Q.head := by simp only [head, hj_head]
        rw [e1, e2]; exact hlink
    · rw [hgetQ i (by omega) hi, hgetP j hjp]
      constructor
      · intro hadj
        rcases hno_cross _ (List.getElem_mem hjp) _ (List.getElem_mem (by omega))
            ((Gm m hm).symm hadj) with ⟨h1, h2⟩
        have hpi := List.pairwise_iff_getElem.mp P.nodup
        have hqi := List.pairwise_iff_getElem.mp Q.nodup
        have hj_last : j = P.verts.length - 1 := by
          rcases Nat.lt_trichotomy j (P.verts.length - 1) with hlt | he | hgt
          · exact (hpi j (P.verts.length - 1) hjp (by omega) hlt h1).elim
          · exact he
          · omega
        have hi_head : i - P.verts.length = 0 := by
          rcases Nat.lt_trichotomy (i - P.verts.length) 0 with hlt | he | hgt
          · omega
          · exact he
          · exact (hqi 0 (i - P.verts.length) hqlen (by omega) hgt h2.symm).elim
        omega
      · intro hor
        have hj_last : j = P.verts.length - 1 := by omega
        have hi_head : i - P.verts.length = 0 := by omega
        have e1 : P.verts[j] = P.last := by simp only [last, hj_last]
        have e2 : Q.verts[i - P.verts.length]'(by omega) = Q.head := by simp only [head, hi_head]
        rw [e1, e2]; exact (Gm m hm).symm hlink
    · rw [hgetQ i (by omega) hi, hgetQ j (by omega) hj,
          Q.adj_iff (i - P.verts.length) (j - P.verts.length) (by omega) (by omega)]
      omega

theorem append_length (P Q : IndPath m hm) (hl hd hc) :
    (P.append Q hl hd hc).verts.length = P.verts.length + Q.verts.length := by
  simp [append]

theorem append_head (P Q : IndPath m hm) (hl hd hc) :
    (P.append Q hl hd hc).head = P.head := by
  simp only [head, append]
  exact List.getElem_append_left (len_pos_of_ne_nil P.ne_nil)

theorem append_last (P Q : IndPath m hm) (hl hd hc) :
    (P.append Q hl hd hc).last = Q.last := by
  simp only [last, append, List.length_append]
  have hq : 0 < Q.verts.length := len_pos_of_ne_nil Q.ne_nil
  rw [List.getElem_append_right (by omega)]
  congr 1; omega

theorem mem_append_iff (P Q : IndPath m hm) (hl hd hc) (x : GmV m) :
    x ∈ (P.append Q hl hd hc).verts ↔ x ∈ P.verts ∨ x ∈ Q.verts :=
  List.mem_append

/-- Append a single vertex `v` to the end of `P`. -/
def snoc (P : IndPath m hm) (v : GmV m)
    (hlink : (Gm m hm).adj P.last v)
    (hnotmem : v ∉ P.verts)
    (hno_other : ∀ x ∈ P.verts, (Gm m hm).adj x v → x = P.last) :
    IndPath m hm :=
  P.append (single v) hlink
    (fun x hx y hy heq => by
      have : y = v := by simpa [single] using hy
      subst this; subst heq; exact hnotmem hx)
    (fun x hx y hy hadj => by
      have : y = v := by simpa [single] using hy
      subst this; exact ⟨hno_other x hx hadj, rfl⟩)

/-- Prepend a single vertex `v` to the front of `P`. -/
def cons (v : GmV m) (P : IndPath m hm)
    (hlink : (Gm m hm).adj v P.head)
    (hnotmem : v ∉ P.verts)
    (hno_other : ∀ y ∈ P.verts, (Gm m hm).adj v y → y = P.head) :
    IndPath m hm :=
  (single v).append P hlink
    (fun x hx y hy heq => by
      have : x = v := by simpa [single] using hx
      subst this; subst heq; exact hnotmem hy)
    (fun x hx y hy hadj => by
      have : x = v := by simpa [single] using hx
      subst this; exact ⟨rfl, hno_other y hy hadj⟩)

/-- Reverse an induced path. -/
def reverse (P : IndPath m hm) : IndPath m hm where
  verts := P.verts.reverse
  ne_nil := by simp [P.ne_nil]
  nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj hlt heq
    rw [List.length_reverse] at hi hj
    rw [List.getElem_reverse, List.getElem_reverse] at heq
    exact List.pairwise_iff_getElem.mp P.nodup (P.verts.length - 1 - j) (P.verts.length - 1 - i)
      (by omega) (by omega) (by omega) heq.symm
  adj_iff := by
    intro i j hi hj
    rw [List.length_reverse] at hi hj
    rw [List.getElem_reverse, List.getElem_reverse,
        P.adj_iff (P.verts.length - 1 - i) (P.verts.length - 1 - j) (by omega) (by omega)]
    omega

theorem reverse_head (P : IndPath m hm) : P.reverse.head = P.last := by
  simp only [head, last, reverse, List.getElem_reverse, Nat.sub_zero]

theorem reverse_last (P : IndPath m hm) : P.reverse.last = P.head := by
  simp only [head, last, reverse, List.length_reverse, List.getElem_reverse]
  congr 1; have := len_pos_of_ne_nil P.ne_nil; omega

theorem reverse_length (P : IndPath m hm) : P.reverse.verts.length = P.verts.length :=
  List.length_reverse

theorem mem_reverse_iff (P : IndPath m hm) (x : GmV m) :
    x ∈ P.reverse.verts ↔ x ∈ P.verts :=
  List.mem_reverse

/-- Apply an automorphism of `Gm m` to an induced path. -/
def mapAut (φ : (Gm m hm).Aut) (P : IndPath m hm) : IndPath m hm where
  verts := P.verts.map φ.toFun
  ne_nil := by simp [P.ne_nil]
  nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj hlt heq
    simp only [List.length_map, List.getElem_map] at hi hj heq
    exact List.pairwise_iff_getElem.mp P.nodup i j hi hj hlt (φ.injective heq)
  adj_iff := by
    intro i j hi hj
    simp only [List.length_map, List.getElem_map] at hi hj ⊢
    rw [← φ.map_adj]
    exact P.adj_iff i j hi hj

theorem mapAut_head (φ : (Gm m hm).Aut) (P : IndPath m hm) :
    (P.mapAut φ).head = φ.toFun P.head := by simp [head, mapAut]

theorem mapAut_last (φ : (Gm m hm).Aut) (P : IndPath m hm) :
    (P.mapAut φ).last = φ.toFun P.last := by simp [last, mapAut]

theorem mapAut_length (φ : (Gm m hm).Aut) (P : IndPath m hm) :
    (P.mapAut φ).verts.length = P.verts.length := by simp [mapAut]

theorem mem_mapAut_iff (φ : (Gm m hm).Aut) (P : IndPath m hm) (y : GmV m) :
    y ∈ (P.mapAut φ).verts ↔ ∃ x ∈ P.verts, φ.toFun x = y := by simp [mapAut]

/-- Global bit-flip automorphism `i^{ab} ↦ i^{!a, !b}`. -/
def bitFlipAut (m : Nat) (hm : m ≥ 3) : (Gm m hm).Aut :=
  rhoEps m hm (fun _ => true)

theorem bitFlipAut_mkV {m : Nat} (hm : m ≥ 3) (i : Nat) (a b : Bool) :
    (bitFlipAut m hm).toFun (mkV m hm i a b) = mkV m hm i (!a) (!b) := by
  simp [bitFlipAut, rhoEps, mkV]

end IndPath

/-! ### Helper: `not_adj` for non-wrap block indices with gap `≥ 2` -/

theorem not_adj_of_gap {m : Nat} (hm : m ≥ 3) {i j : Nat} (hi : i < m) (hj : j < m)
    (h1 : j ≠ i) (h2 : (i + 1) % m ≠ j) (h3 : (j + 1) % m ≠ i) (a b c d : Bool) :
    ¬ (Gm m hm).adj (mkV m hm i a b) (mkV m hm j c d) := by
  rw [adj_mkV_lt_iff hm hi hj]
  rintro (⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
  · exact h1 h
  · exact h2 h.symm
  · exact h3 h.symm

/-! ### Constant-bit runs `[lo; hi]_+^{bb}` and `[hi; lo]_-^{bb}` -/

def runPos {m : Nat} (hm : m ≥ 3) (start len : Nat) (b : Bool)
    (hlen : 1 ≤ len) (hbound : start + len ≤ m ∧ len < m) : IndPath m hm where
  verts := (List.range len).map (fun j => mkV m hm (start + j) b b)
  ne_nil := by simp [show len ≠ 0 by omega]
  nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj hlt heq
    simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range] at hi hj heq
    exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)) heq
  adj_iff := by
    intro i j hi hj
    simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range] at hi hj ⊢
    rw [adj_mkV_nat_iff hm (by omega) (by omega)]
    have hnot : b ≠ !b := by cases b <;> decide
    constructor
    · rintro (⟨_, _, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      · exact (hnot h).elim
      · by_cases hw : start + i + 1 < m
        · rw [ite_eq_left hw] at h; omega
        · rw [ite_eq_right hw] at h
          have hi_last : start + i + 1 = m := by omega
          have hj_0 : start = 0 ∧ j = 0 := ⟨by omega, by omega⟩
          omega
      · by_cases hw : start + j + 1 < m
        · rw [ite_eq_left hw] at h; omega
        · rw [ite_eq_right hw] at h
          have hj_last : start + j + 1 = m := by omega
          have hi_0 : start = 0 ∧ i = 0 := ⟨by omega, by omega⟩
          omega
    · rintro (h | h)
      · right; left; exact ⟨by rw [ite_eq_left (by omega)]; omega, rfl⟩
      · right; right; exact ⟨by rw [ite_eq_left (by omega)]; omega, rfl⟩

theorem runPos_length {m : Nat} (hm : m ≥ 3) (s l : Nat) (b : Bool) (hl hb) :
    (runPos hm s l b hl hb).verts.length = l := by simp [runPos]

theorem runPos_head {m : Nat} (hm : m ≥ 3) (s l : Nat) (b : Bool) (hl hb) :
    (runPos hm s l b hl hb).head = mkV m hm s b b := by simp [IndPath.head, runPos]

theorem runPos_last {m : Nat} (hm : m ≥ 3) (s l : Nat) (b : Bool) (hl hb) :
    (runPos hm s l b hl hb).last = mkV m hm (s + l - 1) b b := by
  simp only [IndPath.last, runPos, List.length_map, List.length_range, List.getElem_map,
    List.getElem_range]
  congr 1; omega

theorem mem_runPos_iff {m : Nat} (hm : m ≥ 3) (s l : Nat) (b : Bool) (hl hb) (v : GmV m) :
    v ∈ (runPos hm s l b hl hb).verts ↔ ∃ x, s ≤ x ∧ x < s + l ∧ v = mkV m hm x b b := by
  simp only [runPos, List.mem_map, List.mem_range]
  exact ⟨fun ⟨j, hj, hv⟩ => ⟨s + j, by omega, by omega, hv.symm⟩,
         fun ⟨x, h1, h2, hv⟩ => ⟨x - s, by omega, by rw [hv]; congr 1; omega⟩⟩

def runNeg {m : Nat} (hm : m ≥ 3) (lo hi : Nat) (b : Bool)
    (hle : lo ≤ hi) (hhi : hi < m ∧ hi - lo + 1 < m) : IndPath m hm :=
  (runPos hm lo (hi - lo + 1) b (by omega) ⟨by omega, hhi.2⟩).reverse

theorem runNeg_length {m : Nat} (hm : m ≥ 3) (lo hi : Nat) (b : Bool) (hle hhi) :
    (runNeg hm lo hi b hle hhi).verts.length = hi - lo + 1 := by
  rw [runNeg, IndPath.reverse_length, runPos_length]

theorem runNeg_head {m : Nat} (hm : m ≥ 3) (lo hi : Nat) (b : Bool) (hle hhi) :
    (runNeg hm lo hi b hle hhi).head = mkV m hm hi b b := by
  rw [runNeg, IndPath.reverse_head, runPos_last]; congr 1; omega

theorem runNeg_last {m : Nat} (hm : m ≥ 3) (lo hi : Nat) (b : Bool) (hle hhi) :
    (runNeg hm lo hi b hle hhi).last = mkV m hm lo b b := by
  rw [runNeg, IndPath.reverse_last, runPos_head]

theorem mem_runNeg_iff {m : Nat} (hm : m ≥ 3) (lo hi : Nat) (b : Bool) (hle hhi) (v : GmV m) :
    v ∈ (runNeg hm lo hi b hle hhi).verts ↔ ∃ x, lo ≤ x ∧ x ≤ hi ∧ v = mkV m hm x b b := by
  rw [runNeg, IndPath.mem_reverse_iff, mem_runPos_iff]
  exact ⟨fun ⟨x, h1, h2, hv⟩ => ⟨x, h1, by omega, hv⟩,
         fun ⟨x, h1, h2, hv⟩ => ⟨x, h1, by omega, hv⟩⟩

/-! ### Compact `+3` bounce chain `B_0` (and `B_1` via `bitFlipAut`) -/

/-- Single 6-vertex bounce unit `B_0(p), (p+2)^{00}` (`p + 2 < m` and `m ≥ 4`):
    `p^{00}, (p+1)^{01}, (p+2)^{11}, (p+1)^{11}, (p+1)^{10}, (p+2)^{00}`. -/
def bounceUnit0 {m : Nat} (hm : m ≥ 3) (p : Nat) (hp : p + 2 < m) (hnowrap : m ≥ 4) : IndPath m hm :=
  have hno_wrap : ∀ a b : Nat, a < m → b < m → (if a + 1 < m then a + 1 else 0) = b →
      a + 1 = b ∨ (a = m - 1 ∧ b = 0) := fun a b ha hb h => by
    by_cases hw : a + 1 < m
    · rw [ite_eq_left hw] at h; exact Or.inl h
    · rw [ite_eq_right hw] at h; exact Or.inr ⟨by omega, h.symm⟩
  have h01 : (Gm m hm).adj (mkV m hm p false false) (mkV m hm (p + 1) false true) :=
    (adj_mkV_nat_iff hm (by omega) (by omega) _ _ _ _).mpr (Or.inr (Or.inl ⟨ite_eq_left (by omega), rfl⟩))
  have h12 : (Gm m hm).adj (mkV m hm (p + 1) false true) (mkV m hm (p + 2) true true) :=
    (adj_mkV_nat_iff hm (by omega) (by omega) _ _ _ _).mpr (Or.inr (Or.inl ⟨ite_eq_left (by omega), rfl⟩))
  have h23 : (Gm m hm).adj (mkV m hm (p + 2) true true) (mkV m hm (p + 1) true true) :=
    (adj_mkV_nat_iff hm (by omega) (by omega) _ _ _ _).mpr (Or.inr (Or.inr ⟨ite_eq_left (by omega), rfl⟩))
  have h34 : (Gm m hm).adj (mkV m hm (p + 1) true true) (mkV m hm (p + 1) true false) :=
    (adj_mkV_nat_iff hm (by omega) (by omega) _ _ _ _).mpr (Or.inl ⟨rfl, rfl, rfl⟩)
  have h45 : (Gm m hm).adj (mkV m hm (p + 1) true false) (mkV m hm (p + 2) false false) :=
    (adj_mkV_nat_iff hm (by omega) (by omega) _ _ _ _).mpr (Or.inr (Or.inl ⟨ite_eq_left (by omega), rfl⟩))
  let P0 := IndPath.single (m := m) (hm := hm) (mkV m hm p false false)
  let P1 := P0.snoc (mkV m hm (p + 1) false true) h01
    (by simp [P0, IndPath.single]; exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)))
    (by intro x hx _; simpa [P0, IndPath.single, IndPath.last] using hx)
  let P2 := P1.snoc (mkV m hm (p + 2) true true) h12
    (by simp [P1, P0, IndPath.snoc, IndPath.append, IndPath.single]
        exact ⟨mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)),
               mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega))⟩)
    (by intro x hx hadj
        simp only [P1, P0, IndPath.snoc, IndPath.append, IndPath.single, IndPath.last,
          List.mem_append, List.mem_singleton, List.length_append, List.length_singleton,
          List.getElem_append_right, List.getElem_singleton, Nat.le_refl, Nat.sub_self,
          List.getElem_cons_zero] at hx ⊢
        rcases hx with rfl | rfl
        · exfalso
          rcases (adj_mkV_nat_iff hm (by omega) (by omega) _ _ _ _).mp hadj with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · omega
          · rcases hno_wrap _ _ (by omega) (by omega) h with e | ⟨e1, e2⟩ <;> omega
          · rcases hno_wrap _ _ (by omega) (by omega) h with e | ⟨e1, e2⟩ <;> omega
        · rfl)
  let P3 := P2.snoc (mkV m hm (p + 1) true true) h23
    (by simp [P2, P1, P0, IndPath.snoc, IndPath.append, IndPath.single]
        exact ⟨mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)),
               mkV_ne_of_lt hm (by omega) (by omega) (Or.inr (Or.inl (Bool.false_ne_true ·.symm))),
               mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega))⟩)
    (by intro x hx hadj
        simp only [P2, P1, P0, IndPath.snoc, IndPath.append, IndPath.single, IndPath.last,
          List.mem_append, List.mem_singleton] at hx
        rcases hx with (rfl | rfl) | rfl
        · exfalso
          rcases (adj_mkV_nat_iff hm (by omega) (by omega) _ _ _ _).mp hadj with ⟨h, _, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
          · omega
          · exact Bool.false_ne_true h
          · rcases hno_wrap _ _ (by omega) (by omega) h with e | ⟨e1, e2⟩ <;> omega
        · exfalso
          rcases (adj_mkV_nat_iff hm (by omega) (by omega) _ _ _ _).mp hadj with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact Bool.false_ne_true h.symm
          · rcases hno_wrap _ _ (by omega) (by omega) h with e | ⟨e1, e2⟩ <;> omega
          · rcases hno_wrap _ _ (by omega) (by omega) h with e | ⟨e1, e2⟩ <;> omega
        · rfl)
  let P4 := P3.snoc (mkV m hm (p + 1) true false) h34
    (by simp [P3, P2, P1, P0, IndPath.snoc, IndPath.append, IndPath.single]
        exact ⟨mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)),
               mkV_ne_of_lt hm (by omega) (by omega) (Or.inr (Or.inl (Bool.false_ne_true ·.symm))),
               mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)),
               mkV_ne_of_lt hm (by omega) (by omega) (Or.inr (Or.inr Bool.false_ne_true))⟩)
    (by intro x hx hadj
        simp only [P3, P2, P1, P0, IndPath.snoc, IndPath.append, IndPath.single, IndPath.last,
          List.mem_append, List.mem_singleton] at hx
        rcases hx with ((rfl | rfl) | rfl) | rfl
        · exfalso
          rcases (adj_mkV_nat_iff hm (by omega) (by omega) _ _ _ _).mp hadj with ⟨h, _, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
          · omega
          · exact Bool.false_ne_true h
          · rcases hno_wrap _ _ (by omega) (by omega) h with e | ⟨e1, e2⟩ <;> omega
        · exfalso
          rcases (adj_mkV_nat_iff hm (by omega) (by omega) _ _ _ _).mp hadj with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact Bool.false_ne_true h.symm
          · rcases hno_wrap _ _ (by omega) (by omega) h with e | ⟨e1, e2⟩ <;> omega
          · rcases hno_wrap _ _ (by omega) (by omega) h with e | ⟨e1, e2⟩ <;> omega
        · exfalso
          rcases (adj_mkV_nat_iff hm (by omega) (by omega) _ _ _ _).mp hadj with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
          · omega
          · rcases hno_wrap _ _ (by omega) (by omega) h with e | ⟨e1, e2⟩ <;> omega
          · exact Bool.false_ne_true h
        · rfl)
  P4.snoc (mkV m hm (p + 2) false false) h45
    (by simp [P4, P3, P2, P1, P0, IndPath.snoc, IndPath.append, IndPath.single]
        exact ⟨mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)),
               mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)),
               mkV_ne_of_lt hm (by omega) (by omega) (Or.inr (Or.inl Bool.false_ne_true)),
               mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)),
               mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega))⟩)
    (by intro x hx hadj
        simp only [P4, P3, P2, P1, P0, IndPath.snoc, IndPath.append, IndPath.single, IndPath.last,
          List.mem_append, List.mem_singleton] at hx
        rcases hx with (((rfl | rfl) | rfl) | rfl) | rfl
        · exfalso
          rcases (adj_mkV_nat_iff hm (by omega) (by omega) _ _ _ _).mp hadj with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · omega
          · rcases hno_wrap _ _ (by omega) (by omega) h with e | ⟨e1, e2⟩ <;> omega
          · rcases hno_wrap _ _ (by omega) (by omega) h with e | ⟨e1, e2⟩ <;> omega
        · exfalso
          rcases (adj_mkV_nat_iff hm (by omega) (by omega) _ _ _ _).mp hadj with ⟨h, _, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
          · omega
          · exact Bool.false_ne_true h.symm
          · rcases hno_wrap _ _ (by omega) (by omega) h with e | ⟨e1, e2⟩ <;> omega
        · exfalso
          rcases (adj_mkV_nat_iff hm (by omega) (by omega) _ _ _ _).mp hadj with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact Bool.false_ne_true h
          · rcases hno_wrap _ _ (by omega) (by omega) h with e | ⟨e1, e2⟩ <;> omega
          · rcases hno_wrap _ _ (by omega) (by omega) h with e | ⟨e1, e2⟩ <;> omega
        · exfalso
          rcases (adj_mkV_nat_iff hm (by omega) (by omega) _ _ _ _).mp hadj with ⟨h, _, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
          · omega
          · exact Bool.false_ne_true h.symm
          · rcases hno_wrap _ _ (by omega) (by omega) h with e | ⟨e1, e2⟩ <;> omega
        · rfl)

/-- Specification of a bounce chain of `n ≥ 1` units on blocks `[p, p + 3*n - 1]`. -/
structure BounceSpec {m : Nat} (hm : m ≥ 3) (p n : Nat) (hb : p + 3 * n < m) where
  path : IndPath m hm
  len_eq : path.verts.length = 6 * n
  head_eq : path.head = mkV m hm p false false
  last_eq : path.last = mkV m hm (p + 3 * n - 1) false false
  mem_bound : ∀ v ∈ path.verts, ∃ q a b, p ≤ q ∧ q ≤ p + 3 * n - 1 ∧ v = mkV m hm q a b ∧
    (q = p → a = false ∧ b = false) ∧
    (q = p + 3 * n - 1 → (a = false ∧ b = false) ∨ (a = true ∧ b = true))

/-- Build a chain of `n ≥ 1` `B_0` bounce units on `[p, p + 3*n - 1]`. -/
def makeBounceChain0 {m : Nat} (hm : m ≥ 3) (hm4 : m ≥ 4) (p : Nat) : (n : Nat) →
    (hn : 1 ≤ n) → (hb : p + 3 * n < m) → BounceSpec hm p n hb
  | 0, hn, _ => (by omega : False).elim
  | 1, _, hb =>
    { path := bounceUnit0 hm p (by omega) hm4
      len_eq := rfl
      head_eq := rfl
      last_eq := by simp [IndPath.last, bounceUnit0, IndPath.snoc, IndPath.append, IndPath.single]
      mem_bound := by
        intro v hv
        simp only [bounceUnit0, IndPath.snoc, IndPath.append, IndPath.single,
          List.mem_append, List.mem_singleton] at hv
        rcases hv with ((((rfl | rfl) | rfl) | rfl) | rfl) | rfl
        · exact ⟨p, false, false, by omega, by omega, rfl, fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩
        · exact ⟨p + 1, false, true, by omega, by omega, rfl, fun h => by omega, fun h => by omega⟩
        · exact ⟨p + 2, true, true, by omega, by omega, rfl, fun h => by omega, fun _ => Or.inr ⟨rfl, rfl⟩⟩
        · exact ⟨p + 1, true, true, by omega, by omega, rfl, fun h => by omega, fun h => by omega⟩
        · exact ⟨p + 1, true, false, by omega, by omega, rfl, fun h => by omega, fun h => by omega⟩
        · exact ⟨p + 2, false, false, by omega, by omega, rfl, fun h => by omega, fun _ => Or.inl ⟨rfl, rfl⟩⟩ }
  | n + 2, _, hb =>
    let unit := bounceUnit0 hm p (by omega) hm4
    let rest := makeBounceChain0 hm hm4 (p + 3) (n + 1) (by omega) (by omega)
    have hlink : (Gm m hm).adj unit.last rest.path.head := by
      have h1 : unit.last = mkV m hm (p + 2) false false := rfl
      rw [h1, rest.head_eq]
      exact (adj_mkV_nat_iff hm (by omega) (by omega) _ _ _ _).mpr (Or.inr (Or.inl ⟨by rw [ite_eq_left (by omega)], rfl⟩))
    have hdisj : ∀ x ∈ unit.verts, ∀ y ∈ rest.path.verts, x ≠ y := by
      intro x hx y hy heq
      rcases rest.mem_bound y hy with ⟨q, a, b, hq1, hq2, rfl, _, _⟩
      simp only [unit, bounceUnit0, IndPath.snoc, IndPath.append, IndPath.single,
        List.mem_append, List.mem_singleton] at hx
      rcases hx with ((((rfl | rfl) | rfl) | rfl) | rfl) | rfl <;>
        exact mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)) heq
    have hno_cross : ∀ x ∈ unit.verts, ∀ y ∈ rest.path.verts,
        (Gm m hm).adj x y → x = unit.last ∧ y = rest.path.head := by
      intro x hx y hy hadj
      rcases rest.mem_bound y hy with ⟨q, a, b, hq1, hq2, rfl, hq_lo, _⟩
      simp only [unit, bounceUnit0, IndPath.snoc, IndPath.append, IndPath.single,
        List.mem_append, List.mem_singleton] at hx
      have hunit_last : unit.last = mkV m hm (p + 2) false false := rfl
      rcases hx with ((((rfl | rfl) | rfl) | rfl) | rfl) | rfl
      · exfalso; exact not_adj_of_gap hm (by omega) (by omega) (by omega)
          (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
          (by by_cases hw : q + 1 < m
              · rw [Nat.mod_eq_of_lt hw]; omega
              · rw [show q + 1 = m by omega, Nat.mod_self]; omega) _ _ _ _ hadj
      · exfalso; exact not_adj_of_gap hm (by omega) (by omega) (by omega)
          (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
          (by by_cases hw : q + 1 < m
              · rw [Nat.mod_eq_of_lt hw]; omega
              · rw [show q + 1 = m by omega, Nat.mod_self]; omega) _ _ _ _ hadj
      · exfalso
        have hq3 : q = p + 3 := by
          rw [adj_mkV_nat_iff hm (by omega) (by omega)] at hadj
          rcases hadj with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (try split at h) <;> omega
        rcases hq_lo hq3 with ⟨rfl, rfl⟩
        rw [hq3, adj_mkV_nat_iff hm (by omega) (by omega)] at hadj
        simp only [Bool.true_eq_false, Bool.false_eq_true, Bool.not_true, and_false, false_and, or_false] at hadj
      · exfalso; exact not_adj_of_gap hm (by omega) (by omega) (by omega)
          (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
          (by by_cases hw : q + 1 < m
              · rw [Nat.mod_eq_of_lt hw]; omega
              · rw [show q + 1 = m by omega, Nat.mod_self]; omega) _ _ _ _ hadj
      · exfalso; exact not_adj_of_gap hm (by omega) (by omega) (by omega)
          (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
          (by by_cases hw : q + 1 < m
              · rw [Nat.mod_eq_of_lt hw]; omega
              · rw [show q + 1 = m by omega, Nat.mod_self]; omega) _ _ _ _ hadj
      · have hq3 : q = p + 3 := by
          rw [adj_mkV_nat_iff hm (by omega) (by omega)] at hadj
          rcases hadj with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (try split at h) <;> omega
        rcases hq_lo hq3 with ⟨rfl, rfl⟩
        exact ⟨hunit_last.symm, by rw [hq3, rest.head_eq]⟩
    { path := unit.append rest.path hlink hdisj hno_cross
      len_eq := by rw [IndPath.append_length, rest.len_eq]; change 6 + 6 * (n + 1) = _; omega
      head_eq := by rw [IndPath.append_head]; rfl
      last_eq := by rw [IndPath.append_last, rest.last_eq]; congr 1; omega
      mem_bound := by
        intro v hv
        rcases (IndPath.mem_append_iff _ _ _ _ _ v).mp hv with h1 | h2
        · simp only [unit, bounceUnit0, IndPath.snoc, IndPath.append, IndPath.single,
            List.mem_append, List.mem_singleton] at h1
          rcases h1 with ((((rfl | rfl) | rfl) | rfl) | rfl) | rfl
          · exact ⟨p, false, false, by omega, by omega, rfl, fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩
          · exact ⟨p + 1, false, true, by omega, by omega, rfl, fun h => by omega, fun h => by omega⟩
          · exact ⟨p + 2, true, true, by omega, by omega, rfl, fun h => by omega, fun h => by omega⟩
          · exact ⟨p + 1, true, true, by omega, by omega, rfl, fun h => by omega, fun h => by omega⟩
          · exact ⟨p + 1, true, false, by omega, by omega, rfl, fun h => by omega, fun h => by omega⟩
          · exact ⟨p + 2, false, false, by omega, by omega, rfl, fun h => by omega, fun h => by omega⟩
        · rcases rest.mem_bound v h2 with ⟨q, a, b, hq1, hq2, rfl, _, hhi⟩
          exact ⟨q, a, b, by omega, by omega, rfl, fun h => by omega,
            fun h => hhi (by omega)⟩ }

/-- Build a chain of `n ≥ 1` `B_1` bounce units on `[p, p + 3*n - 1]` via `bitFlipAut`. -/
def makeBounceChain1 {m : Nat} (hm : m ≥ 3) (hm4 : m ≥ 4) (p n : Nat)
    (hn : 1 ≤ n) (hb : p + 3 * n < m) :
    { P : IndPath m hm //
      P.verts.length = 6 * n ∧
      P.head = mkV m hm p true true ∧
      P.last = mkV m hm (p + 3 * n - 1) true true ∧
      ∀ v ∈ P.verts, ∃ q a b, p ≤ q ∧ q ≤ p + 3 * n - 1 ∧ v = mkV m hm q a b ∧
        (q = p → a = true ∧ b = true) ∧
        (q = p + 3 * n - 1 → (a = true ∧ b = true) ∨ (a = false ∧ b = false)) } :=
  let B0 := makeBounceChain0 hm hm4 p n hn hb
  let φ := IndPath.bitFlipAut m hm
  ⟨B0.path.mapAut φ,
   by rw [IndPath.mapAut_length, B0.len_eq],
   by rw [IndPath.mapAut_head, B0.head_eq, IndPath.bitFlipAut_mkV]; rfl,
   by rw [IndPath.mapAut_last, B0.last_eq, IndPath.bitFlipAut_mkV]; rfl,
   by intro v hv
      rcases (IndPath.mem_mapAut_iff φ B0.path v).mp hv with ⟨x, hx, rfl⟩
      rcases B0.mem_bound x hx with ⟨q, a, b, h1, h2, rfl, hlo, hhi⟩
      rw [IndPath.bitFlipAut_mkV]
      exact ⟨q, !a, !b, h1, h2, rfl,
        fun hq => by rcases hlo hq with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩,
        fun hq => by rcases hhi hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                     · exact Or.inl ⟨rfl, rfl⟩
                     · exact Or.inr ⟨rfl, rfl⟩⟩⟩

end IndSat.Gm
