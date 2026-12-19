/-
  Generalized Choi block-ring graph `Gm m` (`n = 4m`, 5-regular, `m ≥ 3`),
  generalizing Choi (arXiv:2608.24202) from `m = 2q` to arbitrary ring length `m ≥ 3`.

  Vertices: `GmV m = Fin m × Bool × Bool`, writing `mkV m hm i a b` for `i^{ab}`.
  Edges:
    - Matching (intra-block): `i^{ab} ~ i^{a, !b}`
    - Cross (inter-block): `i^{ab} ~ (i+1)^{bc}` (and symmetrically backward)
-/

import Basic

namespace IndSat

/-- Vertex type of `Gm m`: block index `i ∈ Fin m` and two booleans `(a, b)`. -/
abbrev GmV (m : Nat) := Fin m × Bool × Bool

namespace Gm

/-- Construct a vertex `i^{ab}` with `i` reduced mod `m`. -/
def mkV (m : Nat) (hm : m ≥ 3) (i : Nat) (a b : Bool) : GmV m :=
  (⟨i % m, Nat.mod_lt i (by omega)⟩, a, b)

/-- Cyclic successor `i + 1` in `Fin m`. -/
def nextI {m : Nat} (hm : m ≥ 3) (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩

/-- Cyclic predecessor `i - 1` in `Fin m`. -/
def prevI {m : Nat} (hm : m ≥ 3) (i : Fin m) : Fin m :=
  ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩

/-- Cyclic shift `i + d` in `Fin m`. -/
def shiftI {m : Nat} (hm : m ≥ 3) (d : Fin m) (i : Fin m) : Fin m :=
  ⟨(i.val + d.val) % m, Nat.mod_lt _ (by omega)⟩

/-- Cyclic distance `d(i, j) = (j - i) mod m`. -/
def cdist {m : Nat} (_hm : m ≥ 3) (i j : Fin m) : Nat :=
  (j.val + m - i.val) % m

theorem nextI_prevI {m : Nat} (hm : m ≥ 3) (i : Fin m) : nextI hm (prevI hm i) = i := by
  apply Fin.ext
  have hi := i.isLt
  simp only [nextI, prevI]
  by_cases h : i.val = 0
  · rw [h]
    have h1 : (0 + m - 1) % m = m - 1 := by
      rw [show 0 + m - 1 = m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
    rw [h1, show m - 1 + 1 = m by omega, Nat.mod_self]
  · have h1 : (i.val + m - 1) % m = i.val - 1 := by
      rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]

theorem prevI_nextI {m : Nat} (hm : m ≥ 3) (i : Fin m) : prevI hm (nextI hm i) = i := by
  apply Fin.ext
  have hi := i.isLt
  simp only [nextI, prevI]
  by_cases h : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt h, show i.val + 1 + m - 1 = i.val + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · rw [show i.val + 1 = m by omega, Nat.mod_self,
        show 0 + m - 1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    omega

theorem nextI_eq_iff {m : Nat} (hm : m ≥ 3) (i j : Fin m) :
    nextI hm i = j ↔ i = prevI hm j :=
  ⟨fun h => by rw [← h, prevI_nextI], fun h => by rw [h, nextI_prevI]⟩

theorem nextI_ne_self {m : Nat} (hm : m ≥ 3) (i : Fin m) : nextI hm i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [nextI] at hv
  have hi := i.isLt
  by_cases hlt : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · rw [show i.val + 1 = m by omega, Nat.mod_self] at hv; omega

theorem prevI_ne_self {m : Nat} (hm : m ≥ 3) (i : Fin m) : prevI hm i ≠ i := by
  intro h
  have := congrArg (nextI hm) h
  rw [nextI_prevI] at this
  exact nextI_ne_self hm i this.symm

theorem nextI_ne_prevI {m : Nat} (hm : m ≥ 3) (i : Fin m) : nextI hm i ≠ prevI hm i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [nextI, prevI] at hv
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · rw [h0] at hv
    have h1 : (0 + 1) % m = 1 := Nat.mod_eq_of_lt (by omega)
    have h2 : (0 + m - 1) % m = m - 1 := by
      rw [show 0 + m - 1 = m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
    rw [h1, h2] at hv; omega
  · have h2 : (i.val + m - 1) % m = i.val - 1 := by
      rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    by_cases hlt : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt hlt, h2] at hv; omega
    · rw [show i.val + 1 = m by omega, Nat.mod_self, h2] at hv; omega

theorem shiftI_nextI {m : Nat} (hm : m ≥ 3) (d i : Fin m) :
    shiftI hm d (nextI hm i) = nextI hm (shiftI hm d i) := by
  apply Fin.ext
  simp only [shiftI, nextI]
  rw [Nat.mod_add_mod, Nat.mod_add_mod]
  congr 1; omega

theorem shiftI_inj {m : Nat} (hm : m ≥ 3) (d : Fin m) (x y : Fin m) :
    shiftI hm d x = shiftI hm d y ↔ x = y := by
  constructor
  · intro h
    apply Fin.ext
    have hv := congrArg Fin.val h
    simp only [shiftI] at hv
    have hx := x.isLt; have hy := y.isLt; have hd := d.isLt
    have mod_sub : ∀ a : Nat, a < 2 * m → ¬ a < m → a % m = a - m := fun a ha hge => by
      have h1 := Nat.mod_eq_sub_mod (by omega : m ≤ a)
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    by_cases h1 : x.val + d.val < m <;> by_cases h2 : y.val + d.val < m
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
    · rw [Nat.mod_eq_of_lt h1, mod_sub _ (by omega) h2] at hv; omega
    · rw [mod_sub _ (by omega) h1, Nat.mod_eq_of_lt h2] at hv; omega
    · rw [mod_sub _ (by omega) h1, mod_sub _ (by omega) h2] at hv; omega
  · exact congrArg (shiftI hm d)

theorem shiftI_cdist {m : Nat} (hm : m ≥ 3) (i j : Fin m) :
    shiftI hm ⟨(m - i.val) % m, Nat.mod_lt _ (by omega)⟩ j =
    ⟨cdist hm i j, Nat.mod_lt _ (by omega)⟩ := by
  apply Fin.ext
  simp only [shiftI, cdist]
  have hi := i.isLt; have hj := j.isLt
  by_cases h : i.val = 0
  · rw [h, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.sub_zero,
        Nat.add_mod_right]
  · rw [Nat.mod_eq_of_lt (show m - i.val < m by omega)]
    congr 1; omega

theorem shiftI_self_zero {m : Nat} (hm : m ≥ 3) (i : Fin m) :
    shiftI hm ⟨(m - i.val) % m, Nat.mod_lt _ (by omega)⟩ i = ⟨0, by omega⟩ := by
  rw [shiftI_cdist hm i i]
  apply Fin.ext
  simp only [cdist, show i.val + m - i.val = m by omega, Nat.mod_self]

theorem nextI_zero {m : Nat} (hm : m ≥ 3) :
    nextI hm ⟨0, by omega⟩ = ⟨1, by omega⟩ :=
  Fin.ext (by simp only [nextI]; exact Nat.mod_eq_of_lt (by omega))

theorem nextI_one {m : Nat} (hm : m ≥ 3) :
    nextI hm ⟨1, by omega⟩ = ⟨2, by omega⟩ :=
  Fin.ext (by simp only [nextI]; exact Nat.mod_eq_of_lt (by omega))

/-- Adjacency predicate for `Gm m`. -/
def gmAdj (m : Nat) (hm : m ≥ 3) (u v : GmV m) : Prop :=
  let (i, a, b) := u
  let (j, c, d) := v
  (j = i ∧ c = a ∧ d = !b) ∨
  (j = nextI hm i ∧ b = c) ∨
  (i = nextI hm j ∧ d = a)

/-- Decidable instance for `gmAdj`. -/
instance (m : Nat) (hm : m ≥ 3) : DecidableRel (gmAdj m hm) := by
  intro ⟨i, a, b⟩ ⟨j, c, d⟩
  unfold gmAdj
  infer_instance

/-- The generalized Choi graph `Gm m` (`n = 4m`, 5-regular, `m ≥ 3`). -/
def Gm (m : Nat) (hm : m ≥ 3) : SimpleGraph (GmV m) where
  adj := gmAdj m hm
  symm := by
    rintro ⟨i, a, b⟩ ⟨j, c, d⟩ (⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left; refine ⟨h1.symm, h2.symm, ?_⟩; subst h3; cases b <;> rfl
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
  loopless := by
    rintro ⟨i, a, b⟩ (⟨_, _, h3⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
    · cases b <;> cases h3
    · exact nextI_ne_self hm i h1.symm
    · exact nextI_ne_self hm i h1.symm

/-- Explicit 5-element neighborhood list proving 5-regularity. -/
def neighbors (m : Nat) (hm : m ≥ 3) (u : GmV m) : List (GmV m) :=
  let (i, a, b) := u
  [ (i, a, !b),
    (nextI hm i, b, false),
    (nextI hm i, b, true),
    (prevI hm i, false, a),
    (prevI hm i, true, a) ]

theorem neighbors_length (m : Nat) (hm : m ≥ 3) (u : GmV m) :
    (neighbors m hm u).length = 5 := rfl

theorem neighbors_nodup (m : Nat) (hm : m ≥ 3) (u : GmV m) :
    (neighbors m hm u).Nodup := by
  rcases u with ⟨i, a, b⟩
  have h1 : nextI hm i ≠ i := nextI_ne_self hm i
  have h2 : prevI hm i ≠ i := prevI_ne_self hm i
  have h3 : nextI hm i ≠ prevI hm i := nextI_ne_prevI hm i
  simp only [neighbors, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, List.nodup_nil, and_true]
  exact ⟨⟨fun h => h1 (congrArg Prod.fst h).symm,
          fun h => h1 (congrArg Prod.fst h).symm,
          fun h => h2 (congrArg Prod.fst h).symm,
          fun h => h2 (congrArg Prod.fst h).symm⟩,
         ⟨fun h => Bool.false_ne_true (congrArg (fun x => x.2.2) h),
          fun h => h3 (congrArg Prod.fst h),
          fun h => h3 (congrArg Prod.fst h)⟩,
         ⟨fun h => h3 (congrArg Prod.fst h),
          fun h => h3 (congrArg Prod.fst h)⟩,
         ⟨fun h => Bool.false_ne_true (congrArg (fun x => x.2.1) h), by simp⟩⟩

theorem mem_neighbors_iff (m : Nat) (hm : m ≥ 3) (u v : GmV m) :
    v ∈ neighbors m hm u ↔ (Gm m hm).adj u v := by
  rcases u with ⟨i, a, b⟩
  rcases v with ⟨j, c, d⟩
  simp only [neighbors, List.mem_cons, List.not_mem_nil, or_false, Gm, gmAdj]
  constructor
  · rintro (h | h | h | h | h)
    · left; cases h; exact ⟨rfl, rfl, rfl⟩
    · right; left; cases h; exact ⟨rfl, rfl⟩
    · right; left; cases h; exact ⟨rfl, rfl⟩
    · right; right; cases h; exact ⟨(nextI_prevI hm i).symm, rfl⟩
    · right; right; cases h; exact ⟨(nextI_prevI hm i).symm, rfl⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left; subst h1; subst h2; subst h3; rfl
    · subst h1; subst h2; cases d
      · right; left; rfl
      · right; right; left; rfl
    · have hj : j = prevI hm i := (nextI_eq_iff hm j i).mp h1.symm
      subst hj; subst h2; cases c
      · right; right; right; left; rfl
      · right; right; right; right; rfl

/-- Matching edge `i^{ab} ~ i^{a, !b}`. -/
theorem adj_match {m : Nat} (hm : m ≥ 3) (i : Fin m) (a b : Bool) :
    (Gm m hm).adj (i, a, b) (i, a, !b) :=
  Or.inl ⟨rfl, rfl, rfl⟩

/-- Cross edge `i^{ab} ~ (i+1)^{bd}`. -/
theorem adj_cross {m : Nat} (hm : m ≥ 3) (i : Fin m) (a b d : Bool) :
    (Gm m hm).adj (i, a, b) (nextI hm i, b, d) :=
  Or.inr (Or.inl ⟨rfl, rfl⟩)

/-! ### Automorphisms `rhoShift` and `rhoEps` (Choi Lemma 2.1) -/

/-- Cyclic block shift automorphism `ρ_t(i^{ab}) = (i+t)^{ab}`. -/
def rhoShift (m : Nat) (hm : m ≥ 3) (t : Fin m) : (Gm m hm).Aut where
  toFun | (i, a, b) => (shiftI hm t i, a, b)
  invFun | (i, a, b) => (shiftI hm ⟨(m - t.val) % m, Nat.mod_lt _ (by omega)⟩ i, a, b)
  left_inv := by
    rintro ⟨i, a, b⟩
    apply Prod.ext
    · apply Fin.ext
      simp only [shiftI]
      have ht := t.isLt; have hi := i.isLt
      rw [Nat.mod_add_mod]
      by_cases h : t.val = 0
      · rw [h, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt hi]
      · rw [Nat.mod_eq_of_lt (show m - t.val < m by omega),
            show i.val + t.val + (m - t.val) = i.val + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · rfl
  right_inv := by
    rintro ⟨i, a, b⟩
    apply Prod.ext
    · apply Fin.ext
      simp only [shiftI]
      have ht := t.isLt; have hi := i.isLt
      rw [Nat.mod_add_mod]
      by_cases h : t.val = 0
      · rw [h, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt hi]
      · rw [Nat.mod_eq_of_lt (show m - t.val < m by omega),
            show i.val + (m - t.val) + t.val = i.val + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · rfl
  map_adj := by
    rintro ⟨i, a, b⟩ ⟨j, c, d⟩
    simp only [Gm, gmAdj]
    rw [← shiftI_inj hm t j i, ← shiftI_inj hm t j (nextI hm i),
        ← shiftI_inj hm t i (nextI hm j),
        shiftI_nextI hm t i, shiftI_nextI hm t j]

/-- Boundary bit-flip involution `ρ_ε(i^{ab}) = i^{a ⊕ ε_i, b ⊕ ε_{i+1}}`. -/
def rhoEps (m : Nat) (hm : m ≥ 3) (ε : Fin m → Bool) : (Gm m hm).Aut where
  toFun | (i, a, b) => (i, xor a (ε i), xor b (ε (nextI hm i)))
  invFun | (i, a, b) => (i, xor a (ε i), xor b (ε (nextI hm i)))
  left_inv := by
    rintro ⟨i, a, b⟩
    simp only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  right_inv := by
    rintro ⟨i, a, b⟩
    simp only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  map_adj := by
    rintro ⟨i, a, b⟩ ⟨j, c, d⟩
    simp only [Gm, gmAdj]
    have hxor_eq : ∀ x y z : Bool, xor x z = xor y z ↔ x = y := by
      intro x y z; cases x <;> cases y <;> cases z <;> decide
    have hxor_not : ∀ x y z : Bool, xor x z = !(xor y z) ↔ x = !y := by
      intro x y z; cases x <;> cases y <;> cases z <;> decide
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · subst h1; left
        exact ⟨rfl, (hxor_eq _ _ _).mpr h2, (hxor_not _ _ _).mpr h3⟩
      · subst h1; right; left
        exact ⟨rfl, (hxor_eq _ _ _).mpr h2⟩
      · subst h1; right; right
        exact ⟨rfl, (hxor_eq _ _ _).mpr h2⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · subst h1; left
        exact ⟨rfl, (hxor_eq _ _ _).mp h2, (hxor_not _ _ _).mp h3⟩
      · subst h1; right; left
        exact ⟨rfl, (hxor_eq _ _ _).mp h2⟩
      · subst h1; right; right
        exact ⟨rfl, (hxor_eq _ _ _).mp h2⟩

/-- Combined shift + flip automorphism: shift by `-base`, then apply `ε`. -/
def normAut {m : Nat} (hm : m ≥ 3) (base : Fin m) (ε : Fin m → Bool) : (Gm m hm).Aut :=
  (rhoShift m hm ⟨(m - base.val) % m, Nat.mod_lt _ (by omega)⟩).comp (rhoEps m hm ε)

theorem normAut_apply {m : Nat} (hm : m ≥ 3) (base : Fin m) (ε : Fin m → Bool)
    (i : Fin m) (a b : Bool) :
    (normAut hm base ε).toFun (i, a, b) =
      let j : Fin m := ⟨cdist hm base i, Nat.mod_lt _ (by omega)⟩
      (j, xor a (ε j), xor b (ε (nextI hm j))) := by
  dsimp only [normAut, SimpleGraph.Iso.comp, rhoShift, rhoEps]
  rw [shiftI_cdist hm base i]

theorem cdist_self {m : Nat} (hm : m ≥ 3) (i : Fin m) : cdist hm i i = 0 := by
  simp only [cdist, show i.val + m - i.val = m by omega, Nat.mod_self]

theorem cdist_nextI {m : Nat} (hm : m ≥ 3) (i : Fin m) : cdist hm i (nextI hm i) = 1 := by
  have h := shiftI_cdist hm i (nextI hm i)
  rw [shiftI_nextI hm _ i, shiftI_self_zero hm i, nextI_zero hm] at h
  exact (congrArg Fin.val h).symm

theorem mkV_zero {m : Nat} (hm : m ≥ 3) (a b : Bool) :
    mkV m hm 0 a b = (⟨0, by omega⟩, a, b) := rfl

theorem mkV_one {m : Nat} (hm : m ≥ 3) (a b : Bool) :
    mkV m hm 1 a b = (⟨1, by omega⟩, a, b) := by
  unfold mkV; congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))

theorem mkV_lt {m : Nat} (hm : m ≥ 3) {d : Nat} (hd : d < m) (a b : Bool) :
    mkV m hm d a b = (⟨d, hd⟩, a, b) := by
  unfold mkV; congr 1; exact Fin.ext (Nat.mod_eq_of_lt hd)

theorem eq_of_cdist_zero {m : Nat} (hm : m ≥ 3) {i j : Fin m} (h : cdist hm i j = 0) : j = i := by
  have hs : shiftI hm ⟨(m - i.val) % m, Nat.mod_lt _ (by omega)⟩ j =
            shiftI hm ⟨(m - i.val) % m, Nat.mod_lt _ (by omega)⟩ i := by
    rw [shiftI_cdist hm i j, shiftI_self_zero hm i]
    exact Fin.ext h
  exact (shiftI_inj hm _ j i).mp hs

theorem eq_nextI_of_cdist_one {m : Nat} (hm : m ≥ 3) {i j : Fin m} (h : cdist hm i j = 1) :
    j = nextI hm i := by
  have hs : shiftI hm ⟨(m - i.val) % m, Nat.mod_lt _ (by omega)⟩ j =
            shiftI hm ⟨(m - i.val) % m, Nat.mod_lt _ (by omega)⟩ (nextI hm i) := by
    rw [shiftI_cdist hm i j, shiftI_nextI hm _ i, shiftI_self_zero hm i, nextI_zero hm]
    exact Fin.ext h
  exact (shiftI_inj hm _ j (nextI hm i)).mp hs

theorem cdist_symm {m : Nat} (hm : m ≥ 3) (i j : Fin m) (h : cdist hm i j ≠ 0) :
    cdist hm j i = m - cdist hm i j := by
  unfold cdist at h ⊢
  have hi := i.isLt; have hj := j.isLt
  by_cases hle : i.val ≤ j.val
  · have h1 : (j.val + m - i.val) % m = j.val - i.val := by
      rw [show j.val + m - i.val = (j.val - i.val) + m by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1] at h ⊢
    rw [show i.val + m - j.val = m - (j.val - i.val) by omega]
    exact Nat.mod_eq_of_lt (by omega)
  · have h1 : (j.val + m - i.val) % m = j.val + m - i.val :=
      Nat.mod_eq_of_lt (by omega)
    rw [h1]
    rw [show i.val + m - j.val = (i.val - j.val) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    omega

/-- Orbit reduction for edges: every edge maps to either `0^{00}-0^{01}` or `0^{00}-1^{00}`. -/
theorem edge_orbit {m : Nat} (hm : m ≥ 3) (u v : GmV m) (h : (Gm m hm).adj u v) :
    (∃ φ : (Gm m hm).Aut, φ.toFun u = mkV m hm 0 false false ∧ φ.toFun v = mkV m hm 0 false true) ∨
    (∃ φ : (Gm m hm).Aut, φ.toFun u = mkV m hm 0 false false ∧ φ.toFun v = mkV m hm 1 false false) ∨
    (∃ φ : (Gm m hm).Aut, φ.toFun v = mkV m hm 0 false false ∧ φ.toFun u = mkV m hm 1 false false) := by
  rcases u with ⟨i, a, b⟩
  rcases v with ⟨j, c, d⟩
  rcases h with ⟨hji, hca, hdb⟩ | ⟨hj, hbc⟩ | ⟨hi, hda⟩
  · -- Matching edge: i^{ab} - i^{a,!b}
    subst j; subst c; subst d
    left
    let ε : Fin m → Bool := fun x =>
      if x.val = 0 then a else if x.val = 1 then b else false
    refine ⟨normAut hm i ε, ?_, ?_⟩
    · rw [normAut_apply, mkV_zero]
      have h0 : ε ⟨0, by omega⟩ = a := by simp [ε]
      have h1 : ε ⟨1, by omega⟩ = b := by simp [ε]
      simp only [cdist_self hm i, nextI_zero hm, h0, h1, Bool.xor_self]
    · rw [normAut_apply, mkV_zero]
      have h0 : ε ⟨0, by omega⟩ = a := by simp [ε]
      have h1 : ε ⟨1, by omega⟩ = b := by simp [ε]
      simp only [cdist_self hm i, nextI_zero hm, h0, h1, Bool.xor_self]
      cases b <;> rfl
  · -- Forward cross edge: i^{ab} - (i+1)^{bd}
    subst j; subst c
    right; left
    let ε : Fin m → Bool := fun x =>
      if x.val = 0 then a else if x.val = 1 then b else if x.val = 2 then d else false
    refine ⟨normAut hm i ε, ?_, ?_⟩
    · rw [normAut_apply, mkV_zero]
      have h0 : ε ⟨0, by omega⟩ = a := by simp [ε]
      have h1 : ε ⟨1, by omega⟩ = b := by simp [ε]
      simp only [cdist_self hm i, nextI_zero hm, h0, h1, Bool.xor_self]
    · rw [normAut_apply, mkV_one]
      have h1 : ε ⟨1, by omega⟩ = b := by simp [ε]
      have h2 : ε ⟨2, by omega⟩ = d := by simp [ε]
      simp only [cdist_nextI hm i, nextI_one hm, h1, h2, Bool.xor_self]
  · -- Backward cross edge: (j+1)^{da} - j^{cd}
    subst i; subst a
    right; right
    let ε : Fin m → Bool := fun x =>
      if x.val = 0 then c else if x.val = 1 then d else if x.val = 2 then b else false
    refine ⟨normAut hm j ε, ?_, ?_⟩
    · rw [normAut_apply, mkV_zero]
      have h0 : ε ⟨0, by omega⟩ = c := by simp [ε]
      have h1 : ε ⟨1, by omega⟩ = d := by simp [ε]
      simp only [cdist_self hm j, nextI_zero hm, h0, h1, Bool.xor_self]
    · rw [normAut_apply, mkV_one]
      have h1 : ε ⟨1, by omega⟩ = d := by simp [ε]
      have h2 : ε ⟨2, by omega⟩ = b := by simp [ε]
      simp only [cdist_nextI hm j, nextI_one hm, h1, h2, Bool.xor_self]

/-- Helper for unordered pair orbit mapping. -/
def InNonEdgeOrbit (m : Nat) (hm : m ≥ 3) (u v x y : GmV m) : Prop :=
  (∃ φ : (Gm m hm).Aut, φ.toFun u = x ∧ φ.toFun v = y) ∨
  (∃ φ : (Gm m hm).Aut, φ.toFun v = x ∧ φ.toFun u = y)

/-- Helper: map any pair `(i^{ab}, j^{cd})` at distance `2 ≤ d ≤ m - 2` to `(0^{00}, d^{00})`. -/
private theorem map_dist_pair {m : Nat} (hm : m ≥ 3)
    (i j : Fin m) (a b c d : Bool)
    (hd_lo : 2 ≤ cdist hm i j) (hd_hi : cdist hm i j ≤ m - 2) :
    ∃ φ : (Gm m hm).Aut,
      φ.toFun (i, a, b) = mkV m hm 0 false false ∧
      φ.toFun (j, c, d) = mkV m hm (cdist hm i j) false false := by
  let dist := cdist hm i j
  have hdist_lt : dist < m := by omega
  let d1 := (dist + 1) % m
  have hd1_eq : d1 = dist + 1 := Nat.mod_eq_of_lt (by omega)
  let ε : Fin m → Bool := fun x =>
    if x.val = 0 then a
    else if x.val = 1 then b
    else if x.val = dist then c
    else if x.val = d1 then d
    else false
  refine ⟨normAut hm i ε, ?_, ?_⟩
  · rw [normAut_apply, mkV_zero]
    have h0 : ε ⟨0, by omega⟩ = a := by simp [ε]
    have h1 : ε ⟨1, by omega⟩ = b := by simp [ε]
    simp only [cdist_self hm i, nextI_zero hm, h0, h1, Bool.xor_self]
  · rw [normAut_apply, mkV_lt hm hdist_lt]
    have hnext : nextI hm ⟨dist, hdist_lt⟩ = ⟨d1, Nat.mod_lt _ (by omega)⟩ := rfl
    have hcd : ε ⟨dist, hdist_lt⟩ = c := by
      simp only [ε, show dist ≠ 0 by omega, show dist ≠ 1 by omega, ↓reduceIte]
    have hcd1 : ε ⟨d1, Nat.mod_lt _ (by omega)⟩ = d := by
      simp only [ε, hd1_eq, show dist + 1 ≠ 0 by omega, show dist + 1 ≠ 1 by omega,
        show dist + 1 ≠ dist by omega, ↓reduceIte]
    simp only [show (⟨cdist hm i j, _⟩ : Fin m) = ⟨dist, hdist_lt⟩ from rfl, hnext, hcd, hcd1,
      Bool.xor_self]

/-- Orbit reduction for non-edges (Choi Corollary 2.2 generalized to all `m ≥ 3`):
    every non-edge lies in the orbit of one of:
    `0^{00}-0^{10}`, `0^{00}-0^{11}`, `0^{00}-1^{10}`, or `0^{00}-d^{00}` (`2 ≤ d ≤ m / 2`). -/
theorem nonEdge_orbit {m : Nat} (hm : m ≥ 3) (u v : GmV m)
    (hne : u ≠ v) (hna : ¬ (Gm m hm).adj u v) :
    InNonEdgeOrbit m hm u v (mkV m hm 0 false false) (mkV m hm 0 true false) ∨
    InNonEdgeOrbit m hm u v (mkV m hm 0 false false) (mkV m hm 0 true true) ∨
    InNonEdgeOrbit m hm u v (mkV m hm 0 false false) (mkV m hm 1 true false) ∨
    (∃ d : Nat, 2 ≤ d ∧ d ≤ m / 2 ∧
      InNonEdgeOrbit m hm u v (mkV m hm 0 false false) (mkV m hm d false false)) := by
  rcases u with ⟨i, a, b⟩
  rcases v with ⟨j, c, d⟩
  let dist := cdist hm i j
  have hdist_lt : dist < m := Nat.mod_lt _ (by omega)
  by_cases hd0 : dist = 0
  · -- Same block: j = i
    have hj : j = i := eq_of_cdist_zero hm hd0
    subst j
    have hca : c = !a := by
      cases a <;> cases c
      · exfalso; cases b <;> cases d
        · exact hne rfl
        · exact hna (Or.inl ⟨rfl, rfl, rfl⟩)
        · exact hna (Or.inl ⟨rfl, rfl, rfl⟩)
        · exact hne rfl
      · rfl
      · rfl
      · exfalso; cases b <;> cases d
        · exact hne rfl
        · exact hna (Or.inl ⟨rfl, rfl, rfl⟩)
        · exact hna (Or.inl ⟨rfl, rfl, rfl⟩)
        · exact hne rfl
    subst c
    let ε : Fin m → Bool := fun x =>
      if x.val = 0 then a else if x.val = 1 then b else false
    by_cases hbd : d = b
    · subst d; left; left
      refine ⟨normAut hm i ε, ?_, ?_⟩
      · rw [normAut_apply, mkV_zero]
        have h0 : ε ⟨0, by omega⟩ = a := by simp [ε]
        have h1 : ε ⟨1, by omega⟩ = b := by simp [ε]
        simp only [cdist_self hm i, nextI_zero hm, h0, h1, Bool.xor_self]
      · rw [normAut_apply, mkV_zero]
        have h0 : ε ⟨0, by omega⟩ = a := by simp [ε]
        have h1 : ε ⟨1, by omega⟩ = b := by simp [ε]
        simp only [cdist_self hm i, nextI_zero hm, h0, h1, Bool.xor_self]
        cases a <;> rfl
    · have hdn : d = !b := by cases b <;> cases d <;> simp_all
      subst d; right; left; left
      refine ⟨normAut hm i ε, ?_, ?_⟩
      · rw [normAut_apply, mkV_zero]
        have h0 : ε ⟨0, by omega⟩ = a := by simp [ε]
        have h1 : ε ⟨1, by omega⟩ = b := by simp [ε]
        simp only [cdist_self hm i, nextI_zero hm, h0, h1, Bool.xor_self]
      · rw [normAut_apply, mkV_zero]
        have h0 : ε ⟨0, by omega⟩ = a := by simp [ε]
        have h1 : ε ⟨1, by omega⟩ = b := by simp [ε]
        simp only [cdist_self hm i, nextI_zero hm, h0, h1]
        cases a <;> cases b <;> rfl
  · by_cases hd1 : dist = 1
    · -- Adjacent block forward: j = i + 1, b ≠ c
      have hj : j = nextI hm i := eq_nextI_of_cdist_one hm hd1
      have hcb : c = !b := by
        cases b <;> cases c
        · exact (hna (Or.inr (Or.inl ⟨hj, rfl⟩))).elim
        · rfl
        · rfl
        · exact (hna (Or.inr (Or.inl ⟨hj, rfl⟩))).elim
      subst c
      right; right; left; left
      let ε : Fin m → Bool := fun x =>
        if x.val = 0 then a else if x.val = 1 then b else if x.val = 2 then d else false
      refine ⟨normAut hm i ε, ?_, ?_⟩
      · rw [normAut_apply, mkV_zero]
        have h0 : ε ⟨0, by omega⟩ = a := by simp [ε]
        have h1 : ε ⟨1, by omega⟩ = b := by simp [ε]
        simp only [cdist_self hm i, nextI_zero hm, h0, h1, Bool.xor_self]
      · rw [normAut_apply, mkV_one]
        have h1 : ε ⟨1, by omega⟩ = b := by simp [ε]
        have h2 : ε ⟨2, by omega⟩ = d := by simp [ε]
        simp only [show cdist hm i j = 1 from hd1, nextI_one hm, h1, h2, Bool.xor_self]
        cases b <;> rfl
    · by_cases hdm1 : dist = m - 1
      · -- Adjacent block backward: i = j + 1, a ≠ d
        have hd_ji : cdist hm j i = 1 := by
          rw [cdist_symm hm i j hd0]; change m - dist = 1; omega
        have hi : i = nextI hm j := eq_nextI_of_cdist_one hm hd_ji
        have had : a = !d := by
          cases a <;> cases d
          · exact (hna (Or.inr (Or.inr ⟨hi, rfl⟩))).elim
          · rfl
          · rfl
          · exact (hna (Or.inr (Or.inr ⟨hi, rfl⟩))).elim
        subst a
        right; right; left; right
        let ε : Fin m → Bool := fun x =>
          if x.val = 0 then c else if x.val = 1 then d else if x.val = 2 then b else false
        refine ⟨normAut hm j ε, ?_, ?_⟩
        · rw [normAut_apply, mkV_zero]
          have h0 : ε ⟨0, by omega⟩ = c := by simp [ε]
          have h1 : ε ⟨1, by omega⟩ = d := by simp [ε]
          simp only [cdist_self hm j, nextI_zero hm, h0, h1, Bool.xor_self]
        · rw [normAut_apply, mkV_one]
          have h1 : ε ⟨1, by omega⟩ = d := by simp [ε]
          have h2 : ε ⟨2, by omega⟩ = b := by simp [ε]
          simp only [hd_ji, nextI_one hm, h1, h2, Bool.xor_self]
          cases d <;> rfl
      · -- Distance `2 ≤ dist ≤ m - 2`: fold to `min(dist, m - dist) ∈ [2, m/2]`
        right; right; right
        by_cases hhalf : dist ≤ m / 2
        · exact ⟨dist, by omega, hhalf, Or.inl (map_dist_pair hm i j a b c d (by omega) (by omega))⟩
        · have hd_ji : cdist hm j i = m - dist := cdist_symm hm i j hd0
          refine ⟨m - dist, by omega, by omega, Or.inr ?_⟩
          have h := map_dist_pair hm j i c d a b (by omega) (by omega)
          rwa [hd_ji] at h

/-- Master orbit-reduction theorem for `IsInducedSaturated (Gm m hm) k`. -/
theorem isInducedSaturated_of_orbits {m k : Nat} (hm : m ≥ 3) (hk : k ≥ 3)
    (hfree : ¬ (Gm m hm).HasInducedCycle k)
    (hadd_010 : ((Gm m hm).addEdge (mkV m hm 0 false false) (mkV m hm 0 true false)).HasInducedCycle k)
    (hadd_011 : ((Gm m hm).addEdge (mkV m hm 0 false false) (mkV m hm 0 true true)).HasInducedCycle k)
    (hadd_110 : ((Gm m hm).addEdge (mkV m hm 0 false false) (mkV m hm 1 true false)).HasInducedCycle k)
    (hadd_d : ∀ d, 2 ≤ d → d ≤ m / 2 →
      ((Gm m hm).addEdge (mkV m hm 0 false false) (mkV m hm d false false)).HasInducedCycle k)
    (hdel_M : ((Gm m hm).delEdge (mkV m hm 0 false false) (mkV m hm 0 false true)).HasInducedCycle k)
    (hdel_C : ((Gm m hm).delEdge (mkV m hm 0 false false) (mkV m hm 1 false false)).HasInducedCycle k) :
    (Gm m hm).IsInducedSaturated k := by
  refine ⟨hk, hfree, ?_, ?_⟩
  · intro u v hne hna
    rcases nonEdge_orbit hm u v hne hna with h | h | h | ⟨d, hd1, hd2, h⟩
    · rcases h with ⟨φ, h1, h2⟩ | ⟨φ, h1, h2⟩
      · exact SimpleGraph.addEdge_hasInducedCycle_of_aut φ (by rw [h1, h2]; exact hadd_010)
      · exact SimpleGraph.addEdge_hasInducedCycle_of_aut_symm φ (by rw [h1, h2]; exact hadd_010)
    · rcases h with ⟨φ, h1, h2⟩ | ⟨φ, h1, h2⟩
      · exact SimpleGraph.addEdge_hasInducedCycle_of_aut φ (by rw [h1, h2]; exact hadd_011)
      · exact SimpleGraph.addEdge_hasInducedCycle_of_aut_symm φ (by rw [h1, h2]; exact hadd_011)
    · rcases h with ⟨φ, h1, h2⟩ | ⟨φ, h1, h2⟩
      · exact SimpleGraph.addEdge_hasInducedCycle_of_aut φ (by rw [h1, h2]; exact hadd_110)
      · exact SimpleGraph.addEdge_hasInducedCycle_of_aut_symm φ (by rw [h1, h2]; exact hadd_110)
    · rcases h with ⟨φ, h1, h2⟩ | ⟨φ, h1, h2⟩
      · exact SimpleGraph.addEdge_hasInducedCycle_of_aut φ (by rw [h1, h2]; exact hadd_d d hd1 hd2)
      · exact SimpleGraph.addEdge_hasInducedCycle_of_aut_symm φ (by rw [h1, h2]; exact hadd_d d hd1 hd2)
  · intro u v hadj
    rcases edge_orbit hm u v hadj with ⟨φ, h1, h2⟩ | ⟨φ, h1, h2⟩ | ⟨φ, h1, h2⟩
    · exact SimpleGraph.delEdge_hasInducedCycle_of_aut φ (by rw [h1, h2]; exact hdel_M)
    · exact SimpleGraph.delEdge_hasInducedCycle_of_aut φ (by rw [h1, h2]; exact hdel_C)
    · exact SimpleGraph.delEdge_hasInducedCycle_of_aut_symm φ (by rw [h1, h2]; exact hdel_C)

end Gm

end IndSat
