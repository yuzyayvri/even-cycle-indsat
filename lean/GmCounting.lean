/-
  Finite counting utilities and local structural lemmas for induced cycles
  and induced paths in `Gm m` (Lemmas 3.1–3.2 of `02_gm_complete_theorem.md`).
  Zero Mathlib dependencies.
-/

import GmLemmas

namespace IndSat.Gm

/-! ### Tiny zero-mathlib finite summation helpers -/

/-- Sum of `g 0 + g 1 + ... + g (n - 1)`. -/
def sumRange : (n : Nat) → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, g => sumRange n g + g n

theorem sumRange_congr {n : Nat} {g h : Nat → Nat} (hgh : ∀ i, i < n → g i = h i) :
    sumRange n g = sumRange n h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange]
    rw [ih (fun i hi => hgh i (by omega)), hgh n (by omega)]

theorem sumRange_add (n : Nat) (g h : Nat → Nat) :
    sumRange n (fun i => g i + h i) = sumRange n g + sumRange n h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange, ih]; omega

theorem sumRange_const (n c : Nat) : sumRange n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp [sumRange, ih, Nat.succ_mul]

theorem sumRange_le {n : Nat} {g h : Nat → Nat} (hle : ∀ i, i < n → g i ≤ h i) :
    sumRange n g ≤ sumRange n h := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumRange]
    exact Nat.add_le_add (ih (fun i hi => hle i (by omega))) (hle n (by omega))

theorem sumRange_mul_left (n c : Nat) (g : Nat → Nat) :
    sumRange n (fun i => c * g i) = c * sumRange n g := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp [sumRange, ih, Nat.mul_add]

theorem sumRange_zero_of_all {n : Nat} {g : Nat → Nat} (hz : ∀ i, i < n → g i = 0) :
    sumRange n g = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumRange, ih (fun i hi => hz i (by omega)), hz n (by omega)]

theorem sumRange_eq_sum_indicator (n k : Nat) (idx : Nat → Nat)
    (hlt : ∀ p, p < k → idx p < n) :
    sumRange n (fun i => sumRange k (fun p => if idx p = i then 1 else 0)) = k := by
  -- Swap sums
  have swap : ∀ a b (f : Nat → Nat → Nat),
      sumRange a (fun i => sumRange b (fun p => f i p)) =
      sumRange b (fun p => sumRange a (fun i => f i p)) := by
    intro a b f
    induction a with
    | zero =>
      simp only [sumRange]
      exact (sumRange_zero_of_all (fun _ _ => rfl)).symm
    | succ a ih =>
      simp only [sumRange]
      rw [ih, ← sumRange_add]
  rw [swap]
  have hone : ∀ p, p < k → sumRange n (fun i => if idx p = i then 1 else 0) = 1 := by
    intro p hp
    have hlt_p := hlt p hp
    clear hp hlt swap
    induction n with
    | zero => omega
    | succ n ih =>
      simp only [sumRange]
      by_cases heq : idx p = n
      · rw [if_pos heq]
        have hz : sumRange n (fun i => if idx p = i then 1 else 0) = 0 :=
          sumRange_zero_of_all fun i hi => by simp [show idx p ≠ i by omega]
        rw [hz]
      · rw [if_neg heq, Nat.add_zero]
        exact ih (by omega)
  calc sumRange k (fun p => sumRange n (fun i => if idx p = i then 1 else 0))
      = sumRange k (fun _ => 1) := sumRange_congr hone
    _ = k := by rw [sumRange_const, Nat.mul_one]

theorem sumRange_single {n : Nat} {g : Nat → Nat} {j : Nat} (hj : j < n)
    (hzero : ∀ i, i < n → i ≠ j → g i = 0) :
    sumRange n g = g j := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumRange]
    by_cases heq : j = n
    · subst heq
      rw [sumRange_zero_of_all (fun i hi => hzero i (by omega) (by omega)), Nat.zero_add]
    · rw [hzero n (by omega) (Ne.symm heq), Nat.add_zero]
      exact ih (by omega) (fun i hi hne => hzero i (by omega) hne)

theorem sumRange_ge_of_mem {n : Nat} {g : Nat → Nat} {j : Nat} (hj : j < n) :
    g j ≤ sumRange n g := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumRange]
    by_cases heq : j = n
    · subst heq; omega
    · have := ih (by omega); omega

theorem sumRange_pos_of_mem {n : Nat} {g : Nat → Nat} {j : Nat} (hj : j < n) (hp : 0 < g j) :
    0 < sumRange n g :=
  Nat.lt_of_lt_of_le hp (sumRange_ge_of_mem hj)

theorem sumRange_shift_mod (m : Nat) (hm : m ≥ 1) (g : Nat → Nat) :
    sumRange m (fun i => g ((i + m - 1) % m)) = sumRange m (fun i => g (i % m)) := by
  -- Peel off `i = 0` on LHS and `i = m - 1` on RHS
  cases m with
  | zero => omega
  | succ m =>
    have hsplit_head : ∀ (n : Nat) (f : Nat → Nat),
        sumRange (n + 1) f = f 0 + sumRange n (fun i => f (i + 1)) := by
      intro n f
      induction n with
      | zero => simp [sumRange]
      | succ n ih =>
        rw [show sumRange (n + 2) f = sumRange (n + 1) f + f (n + 1) from rfl, ih]
        simp only [sumRange]; omega
    rw [hsplit_head m (fun i => g ((i + (m + 1) - 1) % (m + 1)))]
    rw [show sumRange (m + 1) (fun i => g (i % (m + 1))) =
            sumRange m (fun i => g (i % (m + 1))) + g (m % (m + 1)) from rfl]
    have hhead : (0 + (m + 1) - 1) % (m + 1) = m % (m + 1) := by congr 1; omega
    rw [hhead]
    have htail : sumRange m (fun i => g ((i + 1 + (m + 1) - 1) % (m + 1))) =
                 sumRange m (fun i => g (i % (m + 1))) := by
      apply sumRange_congr
      intro i hi
      congr 1
      rw [show i + 1 + (m + 1) - 1 = i + (m + 1) by omega, Nat.add_mod_right]
    rw [htail]; omega

/-- Indicator sum for a boolean predicate on `Nat`. -/
def countRange (n : Nat) (p : Nat → Bool) : Nat :=
  sumRange n (fun i => if p i then 1 else 0)

theorem countRange_le_length (n : Nat) (p : Nat → Bool) : countRange n p ≤ n := by
  calc countRange n p ≤ sumRange n (fun _ => 1) := sumRange_le fun i _ => by split <;> omega
    _ = n := by rw [sumRange_const, Nat.mul_one]

/-- Helper: if `p` holds for at least 2 distinct indices `< n`, then `countRange n p ≥ 2`. -/
theorem countRange_ge_two {n : Nat} {p : Nat → Bool} {a b : Nat}
    (ha : a < n) (hb : b < n) (hab : a ≠ b) (hpa : p a = true) (hpb : p b = true) :
    2 ≤ countRange n p := by
  let g : Nat → Nat := fun i => if i = a ∨ i = b then 1 else 0
  have hle : sumRange n g ≤ countRange n p := sumRange_le fun i _ => by
    dsimp only [g]
    by_cases h1 : i = a
    · subst h1; simp [hpa]
    · by_cases h2 : i = b
      · subst h2; simp [hpb]
      · simp [h1, h2]
  have h2 : sumRange n g = 2 := by
    have : g = fun i => (if i = a then 1 else 0) + (if i = b then 1 else 0) := by
      funext i; dsimp only [g]
      by_cases h1 : i = a
      · subst h1; simp [hab]
      · by_cases h2 : i = b
        · subst h2; simp [h1]
        · simp [h1, h2]
    rw [this, sumRange_add]
    rw [sumRange_single ha (fun i _ hne => by simp [hne]), if_pos rfl]
    rw [sumRange_single hb (fun i _ hne => by simp [hne]), if_pos rfl]
  omega

/-- Helper: if `p` holds for at least `1` index `< n`, then `countRange n p ≥ 1`. -/
theorem countRange_ge_one {n : Nat} {p : Nat → Bool} {a : Nat}
    (ha : a < n) (hpa : p a = true) :
    1 ≤ countRange n p :=
  sumRange_pos_of_mem ha (by simp [hpa])

/-- Helper: if `p` holds for no index `< n`, then `countRange n p = 0`. -/
theorem countRange_eq_zero {n : Nat} {p : Nat → Bool} (h : ∀ i, i < n → p i = false) :
    countRange n p = 0 :=
  sumRange_zero_of_all fun i hi => by simp [h i hi]

/-! ### Block-level local counts for a sequence of vertices in `Gm m` -/

/-- A sequence of `k` distinct vertices `f : Fin k → GmV m` forming an induced
    cycle (`isCycle = true`) or induced path (`isCycle = false`) in `Gm m`. -/
structure InducedSub (m k : Nat) (hm : m ≥ 3) (isCycle : Bool) where
  f : Fin k → GmV m
  hk : k ≥ 4
  inj : ∀ i j : Fin k, f i = f j → i = j
  adj_iff : ∀ i j : Fin k,
    (Gm m hm).adj (f i) (f j) ↔
      if isCycle then SimpleGraph.cycAdj k i j else SimpleGraph.pathAdj i j

namespace InducedSub

variable {m k : Nat} {hm : m ≥ 3} {isCycle : Bool} (S : InducedSub m k hm isCycle)

/-- Number of edges in the underlying cycle (`k`) or path (`k - 1`). -/
def numEdges (k : Nat) (isCycle : Bool) : Nat :=
  if isCycle then k else k - 1

/-- Check if vertex `v` is in `S`. -/
def inS (v : GmV m) : Bool :=
  decide (∃ p : Fin k, S.f p = v)

theorem inS_iff (v : GmV m) : S.inS v = true ↔ ∃ p : Fin k, S.f p = v :=
  decide_eq_true_iff

theorem inS_false_iff (v : GmV m) : S.inS v = false ↔ ∀ p : Fin k, S.f p ≠ v := by
  constructor
  · intro h p hp
    have := (S.inS_iff v).mpr ⟨p, hp⟩
    rw [h] at this; exact Bool.false_ne_true this
  · intro h
    cases hc : S.inS v
    · rfl
    · rcases (S.inS_iff v).mp hc with ⟨p, hp⟩
      exact (h p hp).elim

/-- The two vertices `u, v` are joined by an edge of `S` (not just `Gm m` —
    since `S` is induced, this is equivalent to `inS u ∧ inS v ∧ adj u v`!). -/
theorem adj_of_inS {u v : GmV m} (hu : S.inS u = true) (hv : S.inS v = true)
    (hadj : (Gm m hm).adj u v) :
    ∃ p q : Fin k, S.f p = u ∧ S.f q = v ∧
      (if isCycle then SimpleGraph.cycAdj k p q else SimpleGraph.pathAdj p q) := by
  rcases (S.inS_iff u).mp hu with ⟨p, hp⟩
  rcases (S.inS_iff v).mp hv with ⟨q, hq⟩
  refine ⟨p, q, hp, hq, (S.adj_iff p q).mp (by rwa [hp, hq])⟩

/-- Every vertex `u` in `S` has degree `≤ 2` in `S`, and degree `= 2` unless it is a path endpoint. -/
theorem no_three_neighbors_inS {u v1 v2 v3 : GmV m}
    (hu : S.inS u = true) (h1 : S.inS v1 = true) (h2 : S.inS v2 = true) (h3 : S.inS v3 = true)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3)
    (a1 : (Gm m hm).adj u v1) (a2 : (Gm m hm).adj u v2) (a3 : (Gm m hm).adj u v3) : False := by
  rcases (S.inS_iff u).mp hu with ⟨p, hp⟩
  rcases (S.inS_iff v1).mp h1 with ⟨q1, hq1⟩
  rcases (S.inS_iff v2).mp h2 with ⟨q2, hq2⟩
  rcases (S.inS_iff v3).mp h3 with ⟨q3, hq3⟩
  have e1 := (S.adj_iff p q1).mp (by rwa [hp, hq1])
  have e2 := (S.adj_iff p q2).mp (by rwa [hp, hq2])
  have e3 := (S.adj_iff p q3).mp (by rwa [hp, hq3])
  have n12 : q1 ≠ q2 := fun h => h12 (by rw [← hq1, ← hq2, h])
  have n13 : q1 ≠ q3 := fun h => h13 (by rw [← hq1, ← hq3, h])
  have n23 : q2 ≠ q3 := fun h => h23 (by rw [← hq2, ← hq3, h])
  have hk := S.hk
  have hdeg2 : ∀ (p q : Fin k),
      (if isCycle then SimpleGraph.cycAdj k p q else SimpleGraph.pathAdj p q) →
      q.val = (p.val + 1) % k ∨ q.val = (p.val + k - 1) % k := by
    intro x y h
    have hx := x.isLt; have hy := y.isLt
    cases isCycle
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      unfold SimpleGraph.pathAdj at h
      rcases h with h | h
      · left; rw [← h, Nat.mod_eq_of_lt (by omega)]
      · right; rw [show x.val + k - 1 = y.val + k by omega, Nat.add_mod_right,
                   Nat.mod_eq_of_lt hy]
    · simp only [↓reduceIte] at h
      unfold SimpleGraph.cycAdj at h
      rcases h with h | h
      · left; exact h.symm
      · right
        by_cases hy1 : y.val + 1 < k
        · rw [Nat.mod_eq_of_lt hy1] at h
          rw [show x.val + k - 1 = y.val + k by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt hy]
        · rw [show y.val + 1 = k by omega, Nat.mod_self] at h
          rw [← h, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  rcases hdeg2 p q1 e1 with c1 | c1 <;>
  rcases hdeg2 p q2 e2 with c2 | c2 <;>
  rcases hdeg2 p q3 e3 with c3 | c3
  · exact n12 (Fin.ext (c1.trans c2.symm))
  · exact n12 (Fin.ext (c1.trans c2.symm))
  · exact n13 (Fin.ext (c1.trans c3.symm))
  · exact n23 (Fin.ext (c2.trans c3.symm))
  · exact n23 (Fin.ext (c2.trans c3.symm))
  · exact n13 (Fin.ext (c1.trans c3.symm))
  · exact n12 (Fin.ext (c1.trans c2.symm))
  · exact n12 (Fin.ext (c1.trans c2.symm))

/-- Helper: signed step `±1 (mod k)` for any edge of `S`. -/
private theorem step_signed (hk : k ≥ 4) (a b : Fin k)
    (h : if isCycle then SimpleGraph.cycAdj k a b else SimpleGraph.pathAdj a b) :
    (b.val + k - a.val) % k = 1 ∨ (b.val + k - a.val) % k = k - 1 := by
  have ha := a.isLt; have hb := b.isLt
  have mod_step : ∀ x y : Nat, x < k → y < k → (x + 1) % k = y → (y + k - x) % k = 1 := by
    intro x y hx hy hxy
    by_cases h1 : x + 1 < k
    · rw [Nat.mod_eq_of_lt h1] at hxy
      rw [show y + k - x = 1 + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [show x + 1 = k by omega, Nat.mod_self] at hxy
      rw [← hxy, Nat.zero_add, show k - x = 1 by omega, Nat.mod_eq_of_lt (by omega)]
  have mod_step_r : ∀ x y : Nat, x < k → y < k → (y + 1) % k = x → (y + k - x) % k = k - 1 := by
    intro x y hx hy hxy
    by_cases h1 : y + 1 < k
    · rw [Nat.mod_eq_of_lt h1] at hxy
      rw [show y + k - x = k - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    · rw [show y + 1 = k by omega, Nat.mod_self] at hxy
      rw [← hxy, Nat.sub_zero, show y + k = (k - 1) + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
  cases isCycle
  · simp only [Bool.false_eq_true, ↓reduceIte, SimpleGraph.pathAdj] at h
    rcases h with h | h
    · left; exact mod_step a.val b.val ha hb (by rw [Nat.mod_eq_of_lt (by omega)]; exact h)
    · right; exact mod_step_r a.val b.val ha hb (by rw [Nat.mod_eq_of_lt (by omega)]; exact h)
  · simp only [↓reduceIte, SimpleGraph.cycAdj] at h
    rcases h with h | h
    · left; exact mod_step a.val b.val ha hb h
    · right; exact mod_step_r a.val b.val ha hb h

private theorem step_eq_fwd (hk : k ≥ 4) (a b : Fin k) (h : (b.val + k - a.val) % k = 1) :
    b.val = (a.val + 1) % k := by
  have ha := a.isLt; have hb := b.isLt
  by_cases hle : a.val ≤ b.val
  · rw [show b.val + k - a.val = (b.val - a.val) + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at h
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at h
    rw [show a.val + 1 = k by omega, Nat.mod_self]; omega

private theorem step_eq_bwd (hk : k ≥ 4) (a b : Fin k) (h : (b.val + k - a.val) % k = k - 1) :
    b.val = (a.val + k - 1) % k := by
  have ha := a.isLt; have hb := b.isLt
  by_cases hle : a.val ≤ b.val
  · rw [show b.val + k - a.val = (b.val - a.val) + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at h
    rw [show a.val + k - 1 = b.val by omega, Nat.mod_eq_of_lt hb]
  · rw [Nat.mod_eq_of_lt (by omega)] at h
    rw [show a.val + k - 1 = b.val + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

private theorem no_backtrack (hk : k ≥ 4) (a b c : Fin k) (hne : a.val ≠ c.val) :
    ((b.val + k - a.val) % k = 1 → (c.val + k - b.val) % k ≠ k - 1) ∧
    ((b.val + k - a.val) % k = k - 1 → (c.val + k - b.val) % k ≠ 1) := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  constructor
  · intro h1 h2
    have e1 := step_eq_fwd hk a b h1
    have e2 := step_eq_bwd hk b c h2
    have hca : c.val = a.val := by
      rw [e2, e1]
      have hsub : ∀ x : Nat, ((x % k) + k - 1) % k = (x + k - 1) % k := fun x => by
        have hx := Nat.mod_lt x (show 0 < k by omega)
        have hdm : x = (x / k) * k + x % k := by rw [Nat.mul_comm]; exact (Nat.div_add_mod x k).symm
        have heq : x + k - 1 = (x % k + k - 1) + (x / k) * k := by omega
        rw [heq, Nat.add_mul_mod_self_right]
      rw [hsub, show a.val + 1 + k - 1 = a.val + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    exact hne hca.symm
  · intro h1 h2
    have e1 := step_eq_bwd hk a b h1
    have e2 := step_eq_fwd hk b c h2
    have hca : c.val = a.val := by
      rw [e2, e1, Nat.mod_add_mod, show a.val + k - 1 + 1 = a.val + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    exact hne hca.symm

private theorem mod_sub_one_mod (x n : Nat) (hn : n ≥ 1) :
    (x % n + n - 1) % n = (x + n - 1) % n := by
  have hx := Nat.mod_lt x (show 0 < n by omega)
  have hdm : x = (x / n) * n + x % n := by rw [Nat.mul_comm]; exact (Nat.div_add_mod x n).symm
  have heq : x + n - 1 = (x % n + n - 1) + (x / n) * n := by omega
  rw [heq, Nat.add_mul_mod_self_right]

private theorem mod_step_sub_two (x k : Nat) (hk : k ≥ 3) :
    ((x + k - 1) % k + k - 1) % k = (x + k - 2) % k := by
  rw [mod_sub_one_mod _ k (by omega)]
  have heq : x + k - 1 + k - 1 = (x + k - 2) + k := by omega
  rw [heq, Nat.add_mod_right]

private theorem mod_step_sub_three (x k : Nat) (hk : k ≥ 4) :
    ((((x + k - 1) % k) + k - 1) % k + k - 1) % k = (x + k - 3) % k := by
  rw [mod_step_sub_two x k (by omega), mod_sub_one_mod _ k (by omega)]
  have heq : x + k - 2 + k - 1 = (x + k - 3) + k := by omega
  rw [heq, Nat.add_mod_right]

private theorem mod_step_sub_four (x k : Nat) (hk : k ≥ 5) :
    (((((x + k - 1) % k) + k - 1) % k + k - 1) % k + k - 1) % k = (x + k - 4) % k := by
  rw [mod_step_sub_three x k (by omega), mod_sub_one_mod _ k (by omega)]
  have heq : x + k - 3 + k - 1 = (x + k - 4) + k := by omega
  rw [heq, Nat.add_mod_right]

private theorem mod_step_sub_five (x k : Nat) (hk : k ≥ 6) :
    ((((((x + k - 1) % k) + k - 1) % k + k - 1) % k + k - 1) % k + k - 1) % k = (x + k - 5) % k := by
  rw [mod_step_sub_four x k (by omega), mod_sub_one_mod _ k (by omega)]
  have heq : x + k - 4 + k - 1 = (x + k - 5) + k := by omega
  rw [heq, Nat.add_mod_right]

private theorem mod_step_sub_six (x k : Nat) (hk : k ≥ 7) :
    (((((((x + k - 1) % k) + k - 1) % k + k - 1) % k + k - 1) % k + k - 1) % k + k - 1) % k =
      (x + k - 6) % k := by
  rw [mod_step_sub_five x k (by omega), mod_sub_one_mod _ k (by omega)]
  have heq : x + k - 5 + k - 1 = (x + k - 6) + k := by omega
  rw [heq, Nat.add_mod_right]

/-- An induced cycle or path of length `k ≥ 4` contains NO triangle (`K_3`). -/
theorem no_triangle_inS {u v w : GmV m}
    (hu : S.inS u = true) (hv : S.inS v = true) (hw : S.inS w = true)
    (huv : (Gm m hm).adj u v) (hvw : (Gm m hm).adj v w) (hwu : (Gm m hm).adj w u) : False := by
  rcases (S.inS_iff u).mp hu with ⟨p0, hp0⟩
  rcases (S.inS_iff v).mp hv with ⟨p1, hp1⟩
  rcases (S.inS_iff w).mp hw with ⟨p2, hp2⟩
  have hk := S.hk
  have s0 := step_signed hk p0 p1 ((S.adj_iff p0 p1).mp (by rwa [hp0, hp1]))
  have s1 := step_signed hk p1 p2 ((S.adj_iff p1 p2).mp (by rwa [hp1, hp2]))
  have s2 := step_signed hk p2 p0 ((S.adj_iff p2 p0).mp (by rwa [hp2, hp0]))
  have n02 : p0.val ≠ p2.val := fun h => (Gm m hm).loopless w (by
    have : u = w := by rw [← hp0, ← hp2, Fin.ext h]
    exact this ▸ hwu)
  have n10 : p1.val ≠ p0.val := fun h => (Gm m hm).loopless u (by
    have : v = u := by rw [← hp1, ← hp0, Fin.ext h]
    exact this ▸ huv)
  have hp0' := p0.isLt
  rcases s0 with h0 | h0
  · have h1 := s1.resolve_right ((no_backtrack hk p0 p1 p2 n02).1 h0)
    have h2 := s2.resolve_right ((no_backtrack hk p1 p2 p0 n10).1 h1)
    have heq := step_eq_fwd hk p2 p0 h2
    rw [step_eq_fwd hk p1 p2 h1, step_eq_fwd hk p0 p1 h0] at heq
    have hmod3 : (((p0.val + 1) % k + 1) % k + 1) % k = (p0.val + 3) % k := by
      simp only [Nat.mod_add_mod, Nat.add_assoc]
    rw [hmod3] at heq
    by_cases hw' : p0.val + 3 < k
    · rw [Nat.mod_eq_of_lt hw'] at heq; omega
    · rw [Nat.mod_eq_sub_mod (by omega : k ≤ p0.val + 3), Nat.mod_eq_of_lt (by omega)] at heq
      omega
  · have h1 := s1.resolve_left ((no_backtrack hk p0 p1 p2 n02).2 h0)
    have h2 := s2.resolve_left ((no_backtrack hk p1 p2 p0 n10).2 h1)
    have heq := step_eq_bwd hk p2 p0 h2
    rw [step_eq_bwd hk p1 p2 h1, step_eq_bwd hk p0 p1 h0, mod_step_sub_three p0.val k hk] at heq
    by_cases hw' : p0.val + k - 3 < k
    · rw [Nat.mod_eq_of_lt hw'] at heq; omega
    · rw [Nat.mod_eq_sub_mod (by omega : k ≤ p0.val + k - 3), Nat.mod_eq_of_lt (by omega)] at heq
      omega

/-- An induced cycle or path of length `k ≥ 5` contains NO `C_4`. -/
theorem no_c4_inS (h5 : k ≥ 5) {u1 u2 u3 u4 : GmV m}
    (h1 : S.inS u1 = true) (h2 : S.inS u2 = true) (h3 : S.inS u3 = true) (h4 : S.inS u4 = true)
    (n13 : u1 ≠ u3) (n24 : u2 ≠ u4)
    (a12 : (Gm m hm).adj u1 u2) (a23 : (Gm m hm).adj u2 u3)
    (a34 : (Gm m hm).adj u3 u4) (a41 : (Gm m hm).adj u4 u1) : False := by
  have hk := S.hk
  rcases (S.inS_iff u1).mp h1 with ⟨p0, hp0⟩
  rcases (S.inS_iff u2).mp h2 with ⟨p1, hp1⟩
  rcases (S.inS_iff u3).mp h3 with ⟨p2, hp2⟩
  rcases (S.inS_iff u4).mp h4 with ⟨p3, hp3⟩
  have s0 := step_signed hk p0 p1 ((S.adj_iff p0 p1).mp (by rwa [hp0, hp1]))
  have s1 := step_signed hk p1 p2 ((S.adj_iff p1 p2).mp (by rwa [hp1, hp2]))
  have s2 := step_signed hk p2 p3 ((S.adj_iff p2 p3).mp (by rwa [hp2, hp3]))
  have s3 := step_signed hk p3 p0 ((S.adj_iff p3 p0).mp (by rwa [hp3, hp0]))
  have ne02 : p0.val ≠ p2.val := fun h => n13 (by rw [← hp0, ← hp2, Fin.ext h])
  have ne13 : p1.val ≠ p3.val := fun h => n24 (by rw [← hp1, ← hp3, Fin.ext h])
  have ne20 : p2.val ≠ p0.val := Ne.symm ne02
  have hp0' := p0.isLt
  rcases s0 with h0 | h0
  · have g1 := s1.resolve_right ((no_backtrack hk p0 p1 p2 ne02).1 h0)
    have g2 := s2.resolve_right ((no_backtrack hk p1 p2 p3 ne13).1 g1)
    have g3 := s3.resolve_right ((no_backtrack hk p2 p3 p0 ne20).1 g2)
    have heq := step_eq_fwd hk p3 p0 g3
    rw [step_eq_fwd hk p2 p3 g2, step_eq_fwd hk p1 p2 g1, step_eq_fwd hk p0 p1 h0] at heq
    have hmod4 : ((((p0.val + 1) % k + 1) % k + 1) % k + 1) % k = (p0.val + 4) % k := by
      simp only [Nat.mod_add_mod, Nat.add_assoc]
    rw [hmod4] at heq
    by_cases hw' : p0.val + 4 < k
    · rw [Nat.mod_eq_of_lt hw'] at heq; omega
    · rw [Nat.mod_eq_sub_mod (by omega : k ≤ p0.val + 4), Nat.mod_eq_of_lt (by omega)] at heq
      omega
  · have g1 := s1.resolve_left ((no_backtrack hk p0 p1 p2 ne02).2 h0)
    have g2 := s2.resolve_left ((no_backtrack hk p1 p2 p3 ne13).2 g1)
    have g3 := s3.resolve_left ((no_backtrack hk p2 p3 p0 ne20).2 g2)
    have heq := step_eq_bwd hk p3 p0 g3
    rw [step_eq_bwd hk p2 p3 g2, step_eq_bwd hk p1 p2 g1, step_eq_bwd hk p0 p1 h0,
        mod_step_sub_four p0.val k h5] at heq
    by_cases hw' : p0.val + k - 4 < k
    · rw [Nat.mod_eq_of_lt hw'] at heq; omega
    · rw [Nat.mod_eq_sub_mod (by omega : k ≤ p0.val + k - 4), Nat.mod_eq_of_lt (by omega)] at heq
      omega

/-- An induced cycle or path of length `k ≥ 7` contains NO `C_6` (Wait: `k ≥ 7`!). -/
theorem no_c6_inS (hk7 : k ≥ 7) {v0 v1 v2 v3 v4 v5 : GmV m}
    (hv0 : S.inS v0 = true) (hv1 : S.inS v1 = true) (hv2 : S.inS v2 = true)
    (hv3 : S.inS v3 = true) (hv4 : S.inS v4 = true) (hv5 : S.inS v5 = true)
    (h01 : (Gm m hm).adj v0 v1) (h12 : (Gm m hm).adj v1 v2) (h23 : (Gm m hm).adj v2 v3)
    (h34 : (Gm m hm).adj v3 v4) (h45 : (Gm m hm).adj v4 v5) (h50 : (Gm m hm).adj v5 v0)
    (n02 : v0 ≠ v2) (n13 : v1 ≠ v3) (n24 : v2 ≠ v4) (n35 : v3 ≠ v5) (n40 : v4 ≠ v0) (n51 : v5 ≠ v1) :
    False := by
  rcases (S.inS_iff v0).mp hv0 with ⟨p0, hp0⟩
  rcases (S.inS_iff v1).mp hv1 with ⟨p1, hp1⟩
  rcases (S.inS_iff v2).mp hv2 with ⟨p2, hp2⟩
  rcases (S.inS_iff v3).mp hv3 with ⟨p3, hp3⟩
  rcases (S.inS_iff v4).mp hv4 with ⟨p4, hp4⟩
  rcases (S.inS_iff v5).mp hv5 with ⟨p5, hp5⟩
  have hk := S.hk
  have s01 := step_signed hk p0 p1 ((S.adj_iff p0 p1).mp (by rwa [hp0, hp1]))
  have s12 := step_signed hk p1 p2 ((S.adj_iff p1 p2).mp (by rwa [hp1, hp2]))
  have s23 := step_signed hk p2 p3 ((S.adj_iff p2 p3).mp (by rwa [hp2, hp3]))
  have s34 := step_signed hk p3 p4 ((S.adj_iff p3 p4).mp (by rwa [hp3, hp4]))
  have s45 := step_signed hk p4 p5 ((S.adj_iff p4 p5).mp (by rwa [hp4, hp5]))
  have s50 := step_signed hk p5 p0 ((S.adj_iff p5 p0).mp (by rwa [hp5, hp0]))
  have ne02 : p0.val ≠ p2.val := fun h => n02 (by rw [← hp0, ← hp2, Fin.ext h])
  have ne13 : p1.val ≠ p3.val := fun h => n13 (by rw [← hp1, ← hp3, Fin.ext h])
  have ne24 : p2.val ≠ p4.val := fun h => n24 (by rw [← hp2, ← hp4, Fin.ext h])
  have ne35 : p3.val ≠ p5.val := fun h => n35 (by rw [← hp3, ← hp5, Fin.ext h])
  have ne40 : p4.val ≠ p0.val := fun h => n40 (by rw [← hp4, ← hp0, Fin.ext h])
  have hp0' := p0.isLt
  rcases s01 with h01 | h01
  · have h12 := s12.resolve_right ((no_backtrack hk p0 p1 p2 ne02).1 h01)
    have h23 := s23.resolve_right ((no_backtrack hk p1 p2 p3 ne13).1 h12)
    have h34 := s34.resolve_right ((no_backtrack hk p2 p3 p4 ne24).1 h23)
    have h45 := s45.resolve_right ((no_backtrack hk p3 p4 p5 ne35).1 h34)
    have h50 := s50.resolve_right ((no_backtrack hk p4 p5 p0 ne40).1 h45)
    have heq := step_eq_fwd hk p5 p0 h50
    rw [step_eq_fwd hk p4 p5 h45, step_eq_fwd hk p3 p4 h34,
        step_eq_fwd hk p2 p3 h23, step_eq_fwd hk p1 p2 h12, step_eq_fwd hk p0 p1 h01] at heq
    simp only [Nat.mod_add_mod] at heq
    rw [show p0.val + 1 + 1 + 1 + 1 + 1 + 1 = p0.val + 6 by omega] at heq
    by_cases hw : p0.val + 6 < k
    · rw [Nat.mod_eq_of_lt hw] at heq; omega
    · rw [Nat.mod_eq_sub_mod (by omega : k ≤ p0.val + 6), Nat.mod_eq_of_lt (by omega)] at heq
      omega
  · have h12 := s12.resolve_left ((no_backtrack hk p0 p1 p2 ne02).2 h01)
    have h23 := s23.resolve_left ((no_backtrack hk p1 p2 p3 ne13).2 h12)
    have h34 := s34.resolve_left ((no_backtrack hk p2 p3 p4 ne24).2 h23)
    have h45 := s45.resolve_left ((no_backtrack hk p3 p4 p5 ne35).2 h34)
    have h50 := s50.resolve_left ((no_backtrack hk p4 p5 p0 ne40).2 h45)
    have heq := step_eq_bwd hk p5 p0 h50
    rw [step_eq_bwd hk p4 p5 h45, step_eq_bwd hk p3 p4 h34,
        step_eq_bwd hk p2 p3 h23, step_eq_bwd hk p1 p2 h12, step_eq_bwd hk p0 p1 h01,
        mod_step_sub_six p0.val k hk7] at heq
    by_cases hw : p0.val + k - 6 < k
    · rw [Nat.mod_eq_of_lt hw] at heq; omega
    · rw [Nat.mod_eq_sub_mod (by omega : k ≤ p0.val + k - 6), Nat.mod_eq_of_lt (by omega)] at heq
      omega

/-! ### Exact definitions of `b_i`, `m_i`, `c_i` and `K_{2,2}` component counts -/

/-- Number of vertices of `S` in block `i`. -/
def bCnt (i : Nat) : Nat :=
  (if S.inS (mkV m hm i false false) then 1 else 0) +
  (if S.inS (mkV m hm i false true)  then 1 else 0) +
  (if S.inS (mkV m hm i true false)  then 1 else 0) +
  (if S.inS (mkV m hm i true true)   then 1 else 0)

/-- Number of matching edges of `S` inside block `i`. -/
def mCnt (i : Nat) : Nat :=
  (if S.inS (mkV m hm i false false) && S.inS (mkV m hm i false true) then 1 else 0) +
  (if S.inS (mkV m hm i true false)  && S.inS (mkV m hm i true true)  then 1 else 0)

/-- Number of cross edges of `S` in `K_{2,2}` component `H_b^{(i)}` between `B_i` and `B_{i+1}`. -/
def hCnt (i : Nat) (b : Bool) : Nat :=
  (if S.inS (mkV m hm i false b) && S.inS (mkV m hm (i + 1) b false) then 1 else 0) +
  (if S.inS (mkV m hm i false b) && S.inS (mkV m hm (i + 1) b true)  then 1 else 0) +
  (if S.inS (mkV m hm i true b)  && S.inS (mkV m hm (i + 1) b false) then 1 else 0) +
  (if S.inS (mkV m hm i true b)  && S.inS (mkV m hm (i + 1) b true)  then 1 else 0)

/-- Number of cross edges of `S` in connection `i` (between `B_i` and `B_{i+1}`). -/
def cCnt (i : Nat) : Nat :=
  S.hCnt i false + S.hCnt i true

theorem bCnt_mod (i : Nat) : S.bCnt (i % m) = S.bCnt i := by
  unfold bCnt mkV; simp only [Nat.mod_mod]

theorem mCnt_mod (i : Nat) : S.mCnt (i % m) = S.mCnt i := by
  unfold mCnt mkV; simp only [Nat.mod_mod]

theorem cCnt_mod (i : Nat) : S.cCnt (i % m) = S.cCnt i := by
  unfold cCnt hCnt mkV; simp only [Nat.mod_mod, Nat.mod_add_mod]

/-- Lemma 3.1 (part 1): Each `K_{2,2}` component `H_b^{(i)}` has at most `2` edges in `S`. -/
theorem hCnt_le_two (i : Nat) (b : Bool) : S.hCnt i b ≤ 2 := by
  let u0 := mkV m hm i false b
  let u1 := mkV m hm i true b
  let v0 := mkV m hm (i + 1) b false
  let v1 := mkV m hm (i + 1) b true
  -- Triangle exclusion: `v0` and `v1` are adjacent, so no `u_a` can coexist with both `v0` and `v1`!
  have hvv : (Gm m hm).adj v0 v1 := (adj_mkV_iff hm _ _ _ _ _ _).mpr (Or.inl ⟨rfl, rfl, rfl⟩)
  have hu0v0 : (Gm m hm).adj u0 v0 := (adj_mkV_iff hm _ _ _ _ _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hu0v1 : (Gm m hm).adj u0 v1 := (adj_mkV_iff hm _ _ _ _ _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hu1v0 : (Gm m hm).adj u1 v0 := (adj_mkV_iff hm _ _ _ _ _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hu1v1 : (Gm m hm).adj u1 v1 := (adj_mkV_iff hm _ _ _ _ _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  cases h_u0 : S.inS u0 <;> cases h_u1 : S.inS u1 <;>
  cases h_v0 : S.inS v0 <;> cases h_v1 : S.inS v1
  all_goals simp only [hCnt, show mkV m hm i false b = u0 from rfl,
    show mkV m hm i true b = u1 from rfl, show mkV m hm (i + 1) b false = v0 from rfl,
    show mkV m hm (i + 1) b true = v1 from rfl, h_u0, h_u1, h_v0, h_v1,
    Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  all_goals try omega
  · exact (S.no_triangle_inS h_u0 h_v0 h_v1 hu0v0 hvv ((Gm m hm).symm hu0v1)).elim

/-- Lemma 3.1 (part 2): `hCnt i b = 2` iff `u0, u1 ∈ S` and EXACTLY one of `v0, v1 ∈ S`. -/
theorem hCnt_eq_two_iff (i : Nat) (b : Bool) :
    S.hCnt i b = 2 ↔
      S.inS (mkV m hm i false b) = true ∧
      S.inS (mkV m hm i true b) = true ∧
      ((S.inS (mkV m hm (i + 1) b false) = true ∧ S.inS (mkV m hm (i + 1) b true) = false) ∨
       (S.inS (mkV m hm (i + 1) b false) = false ∧ S.inS (mkV m hm (i + 1) b true) = true)) := by
  let u0 := mkV m hm i false b
  let u1 := mkV m hm i true b
  let v0 := mkV m hm (i + 1) b false
  let v1 := mkV m hm (i + 1) b true
  have hvv : (Gm m hm).adj v0 v1 := (adj_mkV_iff hm _ _ _ _ _ _).mpr (Or.inl ⟨rfl, rfl, rfl⟩)
  have hu0v0 : (Gm m hm).adj u0 v0 := (adj_mkV_iff hm _ _ _ _ _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hu0v1 : (Gm m hm).adj u0 v1 := (adj_mkV_iff hm _ _ _ _ _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hu1v0 : (Gm m hm).adj u1 v0 := (adj_mkV_iff hm _ _ _ _ _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hu1v1 : (Gm m hm).adj u1 v1 := (adj_mkV_iff hm _ _ _ _ _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  cases h_u0 : S.inS u0 <;> cases h_u1 : S.inS u1 <;>
  cases h_v0 : S.inS v0 <;> cases h_v1 : S.inS v1
  all_goals simp only [hCnt, show mkV m hm i false b = u0 from rfl,
    show mkV m hm i true b = u1 from rfl, show mkV m hm (i + 1) b false = v0 from rfl,
    show mkV m hm (i + 1) b true = v1 from rfl, h_u0, h_u1, h_v0, h_v1,
    Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
    true_and, false_and, and_true, and_false, or_self, or_false, false_or]
  all_goals try exact Iff.rfl
  all_goals try exact (by decide)
  · exact (S.no_triangle_inS h_u1 h_v0 h_v1 hu1v0 hvv ((Gm m hm).symm hu1v1)).elim
  · exact (S.no_triangle_inS h_u0 h_v0 h_v1 hu0v0 hvv ((Gm m hm).symm hu0v1)).elim

/-- Lemma 3.1 (part 3): `cCnt i ≤ 4`, and if `k ≥ 7`, then `cCnt i ≤ 3`! -/
theorem cCnt_le_three (hk7 : k ≥ 7) (i : Nat) : S.cCnt i ≤ 3 := by
  have h0 := S.hCnt_le_two i false
  have h1 := S.hCnt_le_two i true
  by_cases h4 : S.cCnt i = 4
  · exfalso
    have he0 : S.hCnt i false = 2 := by unfold cCnt at h4; omega
    have he1 : S.hCnt i true = 2 := by unfold cCnt at h4; omega
    rcases (S.hCnt_eq_two_iff i false).mp he0 with ⟨u00, u10, hv0⟩
    rcases (S.hCnt_eq_two_iff i true).mp he1 with ⟨u01, u11, hv1⟩
    have hv0_ex : ∃ d0 : Bool, S.inS (mkV m hm (i + 1) false d0) = true := by
      rcases hv0 with ⟨h, _⟩ | ⟨_, h⟩
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    have hv1_ex : ∃ d1 : Bool, S.inS (mkV m hm (i + 1) true d1) = true := by
      rcases hv1 with ⟨h, _⟩ | ⟨_, h⟩
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    rcases hv0_ex with ⟨d0, hd0⟩
    rcases hv1_ex with ⟨d1, hd1⟩
    -- Induced C_6: i^{00} - (i+1)^{0,d0} - i^{10} - i^{11} - (i+1)^{1,d1} - i^{01} - i^{00}
    let w0 := mkV m hm i false false
    let w1 := mkV m hm (i + 1) false d0
    let w2 := mkV m hm i true false
    let w3 := mkV m hm i true true
    let w4 := mkV m hm (i + 1) true d1
    let w5 := mkV m hm i false true
    have hne_i : i % m ≠ (i + 1) % m := by
      intro h
      exact (nextI_ne_self hm ⟨i % m, Nat.mod_lt _ (by omega)⟩)
        (Fin.ext (by simp only [nextI, Nat.mod_add_mod]; exact h.symm))
    exact S.no_c6_inS hk7 u00 hd0 u10 u11 hd1 u01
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
  · unfold cCnt at h4 ⊢; omega

/-- Lemma 3.2 (part 1): If `i^{a,0}` and `i^{a,1}` are both in `S`, then NO vertex of
    `B_{i-1}` with `b = a` is in `S`. -/
theorem match_blocks_prev (i : Nat) (a : Bool)
    (h0 : S.inS (mkV m hm i a false) = true)
    (h1 : S.inS (mkV m hm i a true) = true)
    (c : Bool) :
    S.inS (mkV m hm (i + m - 1) c a) = false := by
  cases h : S.inS (mkV m hm (i + m - 1) c a)
  · rfl
  · exfalso
    have hstep : (i + m - 1 + 1) % m = i % m := by
      rw [show i + m - 1 + 1 = i + m by omega, Nat.add_mod_right]
    exact S.no_triangle_inS h0 h1 h
      ((adj_mkV_iff hm _ _ _ _ _ _).mpr (Or.inl ⟨rfl, rfl, rfl⟩))
      ((adj_mkV_iff hm _ _ _ _ _ _).mpr (Or.inr (Or.inr ⟨hstep.symm, rfl⟩)))
      ((adj_mkV_iff hm _ _ _ _ _ _).mpr (Or.inr (Or.inl ⟨hstep.symm, rfl⟩)))

/-- Helper: every vertex in `S` has degree `2` (for cycles), or `2` except `f 0, f (k-1)` (for paths). -/
theorem sum_deg_inS_eq_two (hcyc : isCycle = true) (u : GmV m) (hu : S.inS u = true) :
    countRange 5 (fun j => match (neighbors m hm u)[j]? with
      | some w => S.inS w
      | none => false) = 2 := by
  rcases (S.inS_iff u).mp hu with ⟨p, hp⟩
  have hk := S.hk
  have hp' := p.isLt
  -- Exactly two indices in `Fin k` are cycle-adjacent to `p`: `q1 = p + 1` and `q2 = p - 1`
  let q1 : Fin k := ⟨(p.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  let q2 : Fin k := ⟨(p.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
  have hne_q : q1 ≠ q2 := by
    intro h; have hv := congrArg Fin.val h; dsimp only [q1, q2] at hv
    have h1 : (p.val + 1) % k = if p.val + 1 < k then p.val + 1 else 0 := by
      by_cases h' : p.val + 1 < k
      · rw [if_pos h', Nat.mod_eq_of_lt h']
      · rw [if_neg h', show p.val + 1 = k by omega, Nat.mod_self]
    have h2 : (p.val + k - 1) % k = if p.val = 0 then k - 1 else p.val - 1 := by
      by_cases h' : p.val = 0
      · rw [if_pos h', h', show 0 + k - 1 = k - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      · rw [if_neg h', show p.val + k - 1 = (p.val - 1) + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2] at hv; split at hv <;> split at hv <;> omega
  have hne_w : S.f q1 ≠ S.f q2 := fun h => hne_q (S.inj _ _ h)
  have hdeg_mem : ∀ w : GmV m,
      ((Gm m hm).adj u w ∧ S.inS w = true) ↔ w = S.f q1 ∨ w = S.f q2 := by
    intro w
    constructor
    · rintro ⟨hadj, hw⟩
      rcases (S.inS_iff w).mp hw with ⟨q, hq⟩
      have hcy : SimpleGraph.cycAdj k p q := by
        have := (S.adj_iff p q).mp (by rwa [hp, hq])
        rwa [hcyc, if_pos rfl] at this
      unfold SimpleGraph.cycAdj at hcy
      rcases hcy with h1 | h2
      · left; rw [← hq]; congr 1; exact Fin.ext h1.symm
      · right; rw [← hq]; congr 1; apply Fin.ext
        have hq' := q.isLt
        by_cases hlt : q.val + 1 < k
        · rw [Nat.mod_eq_of_lt hlt] at h2
          dsimp only [q2]
          rw [show p.val + k - 1 = q.val + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hq']
        · rw [show q.val + 1 = k by omega, Nat.mod_self] at h2
          dsimp only [q2]; rw [← h2, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · rintro (rfl | rfl)
      · refine ⟨?_, (S.inS_iff _).mpr ⟨q1, rfl⟩⟩
        rw [← hp]; apply (S.adj_iff p q1).mpr; rw [hcyc, if_pos rfl]
        left; rfl
      · refine ⟨?_, (S.inS_iff _).mpr ⟨q2, rfl⟩⟩
        rw [← hp]; apply (S.adj_iff p q2).mpr; rw [hcyc, if_pos rfl]
        right; dsimp only [q2]
        rw [Nat.mod_add_mod, show p.val + k - 1 + 1 = p.val + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hp']
  -- Count `w ∈ neighbors u` with `inS w = true`
  have hw1_mem : S.f q1 ∈ neighbors m hm u := (mem_neighbors_iff m hm u _).mpr ((hdeg_mem _).mpr (Or.inl rfl)).1
  have hw2_mem : S.f q2 ∈ neighbors m hm u := (mem_neighbors_iff m hm u _).mpr ((hdeg_mem _).mpr (Or.inr rfl)).1
  have hnd := neighbors_nodup m hm u
  have hlen := neighbors_length m hm u
  -- Helper: `neighbors` has `inS = true` at the exact two distinct indices for `f q1` and `f q2`
  have h_get : ∀ j (hj : j < 5),
      ((match (neighbors m hm u)[j]? with | some w => S.inS w | none => false) = true ↔
       (neighbors m hm u)[j]'(by rw [hlen]; exact hj) = S.f q1 ∨
       (neighbors m hm u)[j]'(by rw [hlen]; exact hj) = S.f q2) := by
    intro j hj
    rw [List.getElem?_eq_getElem (by rw [hlen]; exact hj)]
    dsimp only
    rw [← hdeg_mem]
    exact ⟨fun hs => ⟨(mem_neighbors_iff m hm u _).mp (List.getElem_mem _), hs⟩, fun h => h.2⟩
  have h_find : ∀ x : GmV m, x ∈ neighbors m hm u →
      ∃ j, ∃ (hj : j < 5), (neighbors m hm u)[j]'(by rw [hlen]; exact hj) = x := by
    intro x hx
    rcases List.getElem_of_mem hx with ⟨j, hj, heq⟩
    exact ⟨j, by omega, heq⟩
  rcases h_find (S.f q1) hw1_mem with ⟨j1, hj1, he1⟩
  rcases h_find (S.f q2) hw2_mem with ⟨j2, hj2, he2⟩
  have hne_j : j1 ≠ j2 := fun h => hne_w (by subst h; rw [← he1, he2])
  have hsum_eq : countRange 5 (fun j => match (neighbors m hm u)[j]? with
      | some w => S.inS w | none => false) =
      sumRange 5 (fun j => (if j = j1 then 1 else 0) + (if j = j2 then 1 else 0)) := by
    apply sumRange_congr
    intro j hj
    by_cases h1 : j = j1
    · subst h1
      have htrue : (match (neighbors m hm u)[j]? with | some w => S.inS w | none => false) = true :=
        (h_get j hj).mpr (Or.inl he1)
      simp [htrue, hne_j]
    · by_cases h2 : j = j2
      · subst h2
        have htrue : (match (neighbors m hm u)[j]? with | some w => S.inS w | none => false) = true :=
          (h_get j hj).mpr (Or.inr he2)
        simp [htrue, h1]
      · have hfalse : (match (neighbors m hm u)[j]? with | some w => S.inS w | none => false) = false := by
          cases hc : (match (neighbors m hm u)[j]? with | some w => S.inS w | none => false)
          · rfl
          · rcases (h_get j hj).mp hc with eq1 | eq2
            · have h_inj : ∀ {α} (l : List α), l.Nodup → ∀ (a b : Nat) (ha : a < l.length) (hb : b < l.length),
                  l[a] = l[b] → a = b := by
                intro α l hnd a b ha hb hab
                have hpw := List.pairwise_iff_getElem.mp hnd
                rcases Nat.lt_trichotomy a b with hlt | he | hgt
                · exact (hpw a b ha hb hlt hab).elim
                · exact he
                · exact (hpw b a hb ha hgt hab.symm).elim
              exact (h1 (h_inj _ hnd j j1 (by omega) (by omega) (eq1.trans he1.symm))).elim
            · have h_inj : ∀ {α} (l : List α), l.Nodup → ∀ (a b : Nat) (ha : a < l.length) (hb : b < l.length),
                  l[a] = l[b] → a = b := by
                intro α l hnd a b ha hb hab
                have hpw := List.pairwise_iff_getElem.mp hnd
                rcases Nat.lt_trichotomy a b with hlt | he | hgt
                · exact (hpw a b ha hb hlt hab).elim
                · exact he
                · exact (hpw b a hb ha hgt hab.symm).elim
              exact (h2 (h_inj _ hnd j j2 (by omega) (by omega) (eq2.trans he2.symm))).elim
        simp [hfalse, h1, h2]
  rw [hsum_eq, sumRange_add,
      sumRange_single hj1 (fun i _ h => if_neg h), if_pos rfl,
      sumRange_single hj2 (fun i _ h => if_neg h), if_pos rfl]

/-- Clean degree-2 expansion at `mkV m hm i a b` in any induced cycle. -/
theorem deg_mkV_eq_two (hcyc : isCycle = true) (i : Nat) (a b : Bool)
    (hu : S.inS (mkV m hm i a b) = true) :
    (if S.inS (mkV m hm i a (!b)) then 1 else 0) +
    (if S.inS (mkV m hm (i + 1) b false) then 1 else 0) +
    (if S.inS (mkV m hm (i + 1) b true) then 1 else 0) +
    (if S.inS (mkV m hm (i + m - 1) false a) then 1 else 0) +
    (if S.inS (mkV m hm (i + m - 1) true a) then 1 else 0) = 2 := by
  have h := S.sum_deg_inS_eq_two hcyc (mkV m hm i a b) hu
  have hprev : ((i % m + m - 1) % m) = (i + m - 1) % m := mod_sub_one_mod i m (by omega)
  simp only [countRange, sumRange, neighbors, mkV, nextI, prevI,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Nat.mod_add_mod, Nat.zero_add,
    hprev] at h ⊢
  exact h

/-- Handshaking identity in block `i` for any induced cycle `S`:
    `2 * bCnt i = cCnt (i + m - 1) + cCnt i + 2 * mCnt i`. -/
theorem block_handshake_cycle (hcyc : isCycle = true) (i : Nat) :
    2 * S.bCnt i = S.cCnt (i + m - 1) + S.cCnt i + 2 * S.mCnt i := by
  have hdeg_v : ∀ (a b : Bool),
      (if S.inS (mkV m hm i a b) then 2 else 0) =
      (if S.inS (mkV m hm i a b) && S.inS (mkV m hm i a (!b)) then 1 else 0) +
      (if S.inS (mkV m hm i a b) && S.inS (mkV m hm (i + 1) b false) then 1 else 0) +
      (if S.inS (mkV m hm i a b) && S.inS (mkV m hm (i + 1) b true) then 1 else 0) +
      (if S.inS (mkV m hm (i + m - 1) false a) && S.inS (mkV m hm i a b) then 1 else 0) +
      (if S.inS (mkV m hm (i + m - 1) true a) && S.inS (mkV m hm i a b) then 1 else 0) := by
    intro a b
    cases hu : S.inS (mkV m hm i a b)
    · simp
    · have h := S.deg_mkV_eq_two hcyc i a b hu
      simp only [hu, Bool.true_and, Bool.and_true, ↓reduceIte] at h ⊢
      exact h.symm
  have h00 := hdeg_v false false
  have h01 := hdeg_v false true
  have h10 := hdeg_v true false
  have h11 := hdeg_v true true
  have hmk_step : ∀ a b : Bool, mkV m hm (i + m - 1 + 1) a b = mkV m hm i a b := fun a b => by
    apply (mkV_eq_iff hm _ _ _ _ _ _).mpr
    exact ⟨by rw [show i + m - 1 + 1 = i + m by omega, Nat.add_mod_right], rfl, rfl⟩
  have h_m01 : (S.inS (mkV m hm i false true) && S.inS (mkV m hm i false false)) =
               (S.inS (mkV m hm i false false) && S.inS (mkV m hm i false true)) := by
    cases S.inS (mkV m hm i false true) <;> cases S.inS (mkV m hm i false false) <;> rfl
  have h_m11 : (S.inS (mkV m hm i true true) && S.inS (mkV m hm i true false)) =
               (S.inS (mkV m hm i true false) && S.inS (mkV m hm i true true)) := by
    cases S.inS (mkV m hm i true true) <;> cases S.inS (mkV m hm i true false) <;> rfl
  simp only [Bool.not_false, Bool.not_true, hmk_step, h_m01, h_m11] at h00 h01 h10 h11
  have hb_eq : ∀ b : Bool, (if b = true then 2 else 0) = 2 * (if b = true then 1 else 0) :=
    fun b => by cases b <;> rfl
  simp only [hb_eq] at h00 h01 h10 h11
  have hsum :
      2 * (if S.inS (mkV m hm i false false) = true then 1 else 0) +
      2 * (if S.inS (mkV m hm i false true) = true then 1 else 0) +
      2 * (if S.inS (mkV m hm i true false) = true then 1 else 0) +
      2 * (if S.inS (mkV m hm i true true) = true then 1 else 0) =
      S.cCnt (i + m - 1) + S.cCnt i + 2 * S.mCnt i := by
    rw [h00, h01, h10, h11]
    simp only [cCnt, hCnt, mCnt, hmk_step]
    omega
  simp only [bCnt]
  omega

/-- All `cCnt i` share the same parity in any induced cycle. -/
theorem cCnt_parity_step (hcyc : isCycle = true) (i : Nat) :
    S.cCnt (i + 1) % 2 = S.cCnt i % 2 := by
  have h := S.block_handshake_cycle hcyc (i + 1)
  have hprev : S.cCnt (i + 1 + m - 1) = S.cCnt i := by
    rw [← S.cCnt_mod (i + 1 + m - 1), show i + 1 + m - 1 = i + m by omega,
        Nat.add_mod_right, S.cCnt_mod]
  rw [hprev] at h
  omega

theorem cCnt_parity_const (hcyc : isCycle = true) (i j : Nat) :
    S.cCnt i % 2 = S.cCnt j % 2 := by
  have h0 : ∀ n : Nat, S.cCnt n % 2 = S.cCnt 0 % 2 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [S.cCnt_parity_step hcyc n, ih]
  rw [h0 i, h0 j]

/-- Lemma 3.2 (part 2): In any induced cycle, `mCnt i ≥ 1` implies `cCnt i ≥ 2`. -/
theorem cCnt_ge_two_of_mCnt_pos (hcyc : isCycle = true) (i : Nat) (hm1 : 1 ≤ S.mCnt i) :
    2 ≤ S.cCnt i := by
  have ha_ex : ∃ a : Bool,
      S.inS (mkV m hm i a false) = true ∧ S.inS (mkV m hm i a true) = true := by
    unfold mCnt at hm1
    cases h00 : S.inS (mkV m hm i false false) <;> cases h01 : S.inS (mkV m hm i false true) <;>
    cases h10 : S.inS (mkV m hm i true false) <;> cases h11 : S.inS (mkV m hm i true true) <;>
    simp_all
  rcases ha_ex with ⟨a, h0, h1⟩
  have hno0 := S.match_blocks_prev i a h0 h1 false
  have hno1 := S.match_blocks_prev i a h0 h1 true
  have hdeg_ex : ∀ b : Bool,
      S.inS (mkV m hm (i + 1) b false) = true ∨ S.inS (mkV m hm (i + 1) b true) = true := by
    intro b
    have hu : S.inS (mkV m hm i a b) = true := by cases b <;> assumption
    have h := S.deg_mkV_eq_two hcyc i a b hu
    rw [hno0, hno1] at h
    cases hf : S.inS (mkV m hm (i + 1) b false) <;> cases ht : S.inS (mkV m hm (i + 1) b true)
    · simp [hf, ht] at h; cases b <;> simp_all
    · right; rfl
    · left; rfl
    · left; rfl
  have hh0 : 1 ≤ S.hCnt i false := by
    rcases hdeg_ex false with hf | ht
    · unfold hCnt; cases a <;> simp [h0, hf] <;> omega
    · unfold hCnt; cases a <;> simp [h0, ht] <;> omega
  have hh1 : 1 ≤ S.hCnt i true := by
    rcases hdeg_ex true with hf | ht
    · unfold hCnt; cases a <;> simp [h1, hf] <;> omega
    · unfold hCnt; cases a <;> simp [h1, ht] <;> omega
  unfold cCnt; omega

/-- Lemma 3.2 (part 3): If `k ≥ 7` and `isCycle = true`, then `mCnt i ≤ 1`. -/
theorem mCnt_le_one (hcyc : isCycle = true) (hk7 : k ≥ 7) (i : Nat) : S.mCnt i ≤ 1 := by
  by_cases h2 : S.mCnt i = 2
  · exfalso
    unfold mCnt at h2
    have h00 : S.inS (mkV m hm i false false) = true := by
      cases hA : S.inS (mkV m hm i false false) <;> cases hB : S.inS (mkV m hm i false true) <;>
      cases hC : S.inS (mkV m hm i true false) <;> cases hD : S.inS (mkV m hm i true true) <;>
      simp_all
    have h01 : S.inS (mkV m hm i false true) = true := by
      cases hA : S.inS (mkV m hm i false false) <;> cases hB : S.inS (mkV m hm i false true) <;>
      cases hC : S.inS (mkV m hm i true false) <;> cases hD : S.inS (mkV m hm i true true) <;>
      simp_all
    have h10 : S.inS (mkV m hm i true false) = true := by
      cases hA : S.inS (mkV m hm i false false) <;> cases hB : S.inS (mkV m hm i false true) <;>
      cases hC : S.inS (mkV m hm i true false) <;> cases hD : S.inS (mkV m hm i true true) <;>
      simp_all
    have h11 : S.inS (mkV m hm i true true) = true := by
      cases hA : S.inS (mkV m hm i false false) <;> cases hB : S.inS (mkV m hm i false true) <;>
      cases hC : S.inS (mkV m hm i true false) <;> cases hD : S.inS (mkV m hm i true true) <;>
      simp_all
    have hno_prev : ∀ c a : Bool, S.inS (mkV m hm (i + m - 1) c a) = false := fun c a => by
      cases a
      · exact S.match_blocks_prev i false h00 h01 c
      · exact S.match_blocks_prev i true h10 h11 c
    have hex_next : ∀ b : Bool,
        S.inS (mkV m hm (i + 1) b false) = true ∨ S.inS (mkV m hm (i + 1) b true) = true := by
      intro b
      have hu : S.inS (mkV m hm i false b) = true := by cases b <;> assumption
      have h := S.deg_mkV_eq_two hcyc i false b hu
      rw [hno_prev false false, hno_prev true false] at h
      cases hf : S.inS (mkV m hm (i + 1) b false) <;> cases ht : S.inS (mkV m hm (i + 1) b true)
      · simp [hf, ht] at h; cases b <;> simp_all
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
  · have : S.mCnt i ≤ 2 := by unfold mCnt; split <;> split <;> omega
    omega

/-- Total block count equals `k`. -/
theorem sum_bCnt_eq_k : sumRange m S.bCnt = k := by
  have hb_eq : ∀ i : Nat, i < m →
      S.bCnt i = sumRange k (fun p => if (S.f ⟨p % k, Nat.mod_lt _ (by have := S.hk; omega)⟩).1.val = i then 1 else 0) := by
    intro i hi
    have hv_eq : ∀ a b : Bool,
        (if S.inS (mkV m hm i a b) then 1 else 0) =
        sumRange k (fun p => if S.f ⟨p % k, Nat.mod_lt _ (by have := S.hk; omega)⟩ = mkV m hm i a b then 1 else 0) := by
      intro a b
      cases hc : S.inS (mkV m hm i a b)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        symm
        apply sumRange_zero_of_all
        intro p hp
        have := (S.inS_false_iff _).mp hc ⟨p, by omega⟩
        simp [Nat.mod_eq_of_lt hp, this]
      · simp only [↓reduceIte]
        rcases (S.inS_iff _).mp hc with ⟨q, hq⟩
        symm
        rw [sumRange_single q.isLt]
        · simp [Nat.mod_eq_of_lt q.isLt, hq]
        · intro p hp hne
          rw [if_neg]
          intro heq
          have : (⟨p % k, Nat.mod_lt _ (by have := S.hk; omega)⟩ : Fin k) = q :=
            S.inj _ _ (heq.trans hq.symm)
          have := congrArg Fin.val this
          dsimp only at this
          rw [Nat.mod_eq_of_lt hp] at this
          exact hne this
    simp only [bCnt, hv_eq, ← sumRange_add]
    apply sumRange_congr
    intro p hp
    rcases hv : S.f ⟨p % k, Nat.mod_lt _ (by have := S.hk; omega)⟩ with ⟨idx, a, b⟩
    have hmk : ∀ a' b', (idx, a, b) = mkV m hm i a' b' ↔ idx.val = i ∧ a = a' ∧ b = b' := by
      intro a' b'; simp [mkV, Prod.mk.injEq, Fin.ext_iff, Nat.mod_eq_of_lt hi]
    simp only [hmk]
    by_cases he : idx.val = i
    · cases a <;> cases b <;> simp [he]
    · simp [he]
  rw [sumRange_congr hb_eq]
  exact sumRange_eq_sum_indicator m k
    (fun p => (S.f ⟨p % k, Nat.mod_lt _ (by have := S.hk; omega)⟩).1.val)
    (fun _ _ => (S.f _).1.isLt)

/-- Total edge count identity for any induced cycle: `∑ c_i + ∑ m_i = k`. -/
theorem sum_cCnt_add_mCnt_cycle (hcyc : isCycle = true) :
    sumRange m S.cCnt + sumRange m S.mCnt = k := by
  have hsum : sumRange m (fun i => 2 * S.bCnt i) =
              sumRange m (fun i => S.cCnt (i + m - 1) + S.cCnt i + 2 * S.mCnt i) :=
    sumRange_congr fun i _ => S.block_handshake_cycle hcyc i
  rw [sumRange_mul_left, S.sum_bCnt_eq_k] at hsum
  rw [sumRange_add, sumRange_add, sumRange_mul_left] at hsum
  have hshift : sumRange m (fun i => S.cCnt (i + m - 1)) = sumRange m S.cCnt := by
    have := sumRange_shift_mod m (by omega) S.cCnt
    have h1 : sumRange m (fun i => S.cCnt ((i + m - 1) % m)) =
              sumRange m (fun i => S.cCnt (i + m - 1)) :=
      sumRange_congr fun i _ => S.cCnt_mod _
    have h2 : sumRange m (fun i => S.cCnt (i % m)) = sumRange m S.cCnt :=
      sumRange_congr fun i _ => S.cCnt_mod _
    rw [h1, h2] at this; exact this
  rw [hshift] at hsum
  omega

end InducedSub

end IndSat.Gm
