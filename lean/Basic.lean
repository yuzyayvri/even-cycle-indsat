/-
  Core definitions for simple graphs, induced cycles, induced saturation,
  graph isomorphisms, and path/chorded-cycle certificates.
  Self-contained Lean 4 core (no external dependencies).
-/

namespace IndSat

/-- A simple undirected graph on vertex type `V`. -/
structure SimpleGraph (V : Type u) where
  adj : V → V → Prop
  symm : ∀ {u v : V}, adj u v → adj v u
  loopless : ∀ v : V, ¬ adj v v

namespace SimpleGraph

variable {V : Type u} {W : Type v}

/-- Two distinct vertices are adjacent in a `k`-cycle (`k ≥ 3`). -/
def cycAdj (k : Nat) (i j : Fin k) : Prop :=
  (i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val

theorem cycAdj_symm {k : Nat} {i j : Fin k} (h : cycAdj k i j) : cycAdj k j i :=
  h.symm

theorem cycAdj_irrefl {k : Nat} (hk : k ≥ 3) (i : Fin k) : ¬ cycAdj k i i := by
  unfold cycAdj
  intro h
  have hi := i.isLt
  rcases h with h | h <;> (
    by_cases h1 : i.val + 1 < k
    · rw [Nat.mod_eq_of_lt h1] at h; omega
    · have : i.val + 1 = k := by omega
      rw [this, Nat.mod_self] at h; omega
  )

/-- Adjacency in a `k`-path (`0 - 1 - ... - (k-1)`). -/
def pathAdj {k : Nat} (i j : Fin k) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val

theorem pathAdj_symm {k : Nat} {i j : Fin k} (h : pathAdj i j) : pathAdj j i :=
  h.symm

/-- Add an undirected edge between `u` and `v` (no-op if `u = v`). -/
def addEdge (G : SimpleGraph V) (u v : V) : SimpleGraph V where
  adj x y := G.adj x y ∨ (x ≠ y ∧ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)))
  symm := by
    intro x y h
    rcases h with h | ⟨hne, h⟩
    · exact Or.inl (G.symm h)
    · exact Or.inr ⟨hne.symm, h.symm.elim (fun ⟨hx, hy⟩ => Or.inl ⟨hy, hx⟩) (fun ⟨hx, hy⟩ => Or.inr ⟨hy, hx⟩)⟩
  loopless := by
    intro x h
    rcases h with h | ⟨hne, _⟩
    · exact G.loopless x h
    · exact hne rfl

/-- Delete an undirected edge between `u` and `v`. -/
def delEdge (G : SimpleGraph V) (u v : V) : SimpleGraph V where
  adj x y := G.adj x y ∧ ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))
  symm := by
    intro x y ⟨h, hn⟩
    refine ⟨G.symm h, ?_⟩
    intro h'
    exact hn (h'.symm.elim (fun ⟨hx, hy⟩ => Or.inl ⟨hy, hx⟩) (fun ⟨hx, hy⟩ => Or.inr ⟨hy, hx⟩))
  loopless := fun x ⟨h, _⟩ => G.loopless x h

theorem addEdge_comm (G : SimpleGraph V) (u v : V) :
    ∀ x y, (G.addEdge u v).adj x y ↔ (G.addEdge v u).adj x y := by
  intro x y
  simp [addEdge, or_comm]

theorem delEdge_comm (G : SimpleGraph V) (u v : V) :
    ∀ x y, (G.delEdge u v).adj x y ↔ (G.delEdge v u).adj x y := by
  intro x y
  simp [delEdge, or_comm]

/-- A graph isomorphism between `G` and `H`. -/
structure Iso (G : SimpleGraph V) (H : SimpleGraph W) where
  toFun : V → W
  invFun : W → V
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_adj : ∀ {x y}, G.adj x y ↔ H.adj (toFun x) (toFun y)

namespace Iso

def symm {G : SimpleGraph V} {H : SimpleGraph W} (φ : Iso G H) : Iso H G where
  toFun := φ.invFun
  invFun := φ.toFun
  left_inv := φ.right_inv
  right_inv := φ.left_inv
  map_adj := by
    intro x y
    have h := φ.map_adj (x := φ.invFun x) (y := φ.invFun y)
    rw [φ.right_inv x, φ.right_inv y] at h
    exact h.symm

def comp {U : Type w} {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}
    (φ : Iso G H) (ψ : Iso H K) : Iso G K where
  toFun x := ψ.toFun (φ.toFun x)
  invFun z := φ.invFun (ψ.invFun z)
  left_inv x := by simp [ψ.left_inv, φ.left_inv]
  right_inv z := by simp [φ.right_inv, ψ.right_inv]
  map_adj := fun {x y} => Iff.trans φ.map_adj ψ.map_adj

def refl (G : SimpleGraph V) : Iso G G where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_adj := Iff.rfl

theorem injective {G : SimpleGraph V} {H : SimpleGraph W} (φ : Iso G H) :
    ∀ {x y}, φ.toFun x = φ.toFun y → x = y := by
  intro x y h
  have := congrArg φ.invFun h
  simpa [φ.left_inv] using this

theorem ne_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : Iso G H) (x y : V) :
    φ.toFun x ≠ φ.toFun y ↔ x ≠ y := by
  constructor
  · intro h heq; exact h (congrArg φ.toFun heq)
  · intro h heq; exact h (φ.injective heq)

theorem eq_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : Iso G H) (x y : V) :
    φ.toFun x = φ.toFun y ↔ x = y :=
  ⟨φ.injective, congrArg φ.toFun⟩

def mapAddEdge {G : SimpleGraph V} {H : SimpleGraph W} (φ : Iso G H) (u v : V) :
    Iso (G.addEdge u v) (H.addEdge (φ.toFun u) (φ.toFun v)) where
  toFun := φ.toFun
  invFun := φ.invFun
  left_inv := φ.left_inv
  right_inv := φ.right_inv
  map_adj := by
    intro x y
    simp only [addEdge, φ.map_adj, φ.ne_iff, φ.eq_iff]

def mapDelEdge {G : SimpleGraph V} {H : SimpleGraph W} (φ : Iso G H) (u v : V) :
    Iso (G.delEdge u v) (H.delEdge (φ.toFun u) (φ.toFun v)) where
  toFun := φ.toFun
  invFun := φ.invFun
  left_inv := φ.left_inv
  right_inv := φ.right_inv
  map_adj := by
    intro x y
    simp only [delEdge, φ.map_adj, φ.eq_iff]

end Iso

/-- An automorphism of `G`. -/
abbrev Aut (G : SimpleGraph V) := Iso G G

/-- `f : Fin k → V` witnesses an induced `k`-cycle in `G` (`k ≥ 3`). -/
def IsInducedCycle (G : SimpleGraph V) (k : Nat) (f : Fin k → V) : Prop :=
  k ≥ 3 ∧
  (∀ i j : Fin k, f i = f j → i = j) ∧
  (∀ i j : Fin k, G.adj (f i) (f j) ↔ cycAdj k i j)

/-- `G` contains an induced `k`-cycle. -/
def HasInducedCycle (G : SimpleGraph V) (k : Nat) : Prop :=
  ∃ f : Fin k → V, G.IsInducedCycle k f

/-- `G` is `C_k`-induced-saturated. -/
def IsInducedSaturated (G : SimpleGraph V) (k : Nat) : Prop :=
  k ≥ 3 ∧
  ¬ G.HasInducedCycle k ∧
  (∀ u v : V, u ≠ v → ¬ G.adj u v → (G.addEdge u v).HasInducedCycle k) ∧
  (∀ u v : V, G.adj u v → (G.delEdge u v).HasInducedCycle k)

theorem IsInducedCycle.mapIso {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : Iso G H) {k : Nat} {f : Fin k → V} (hf : G.IsInducedCycle k f) :
    H.IsInducedCycle k (fun i => φ.toFun (f i)) := by
  refine ⟨hf.1, ?_, ?_⟩
  · intro i j h
    exact hf.2.1 i j (φ.injective h)
  · intro i j
    rw [← φ.map_adj]
    exact hf.2.2 i j

theorem HasInducedCycle.mapIso {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : Iso G H) {k : Nat} (h : G.HasInducedCycle k) :
    H.HasInducedCycle k := by
  rcases h with ⟨f, hf⟩
  exact ⟨fun i => φ.toFun (f i), hf.mapIso φ⟩

theorem HasInducedCycle.congrAdj {G H : SimpleGraph V}
    (h : ∀ x y, G.adj x y ↔ H.adj x y) {k : Nat} :
    G.HasInducedCycle k ↔ H.HasInducedCycle k := by
  constructor
  · rintro ⟨f, hk, hinj, hadj⟩
    exact ⟨f, hk, hinj, fun i j => (h _ _).symm.trans (hadj i j)⟩
  · rintro ⟨f, hk, hinj, hadj⟩
    exact ⟨f, hk, hinj, fun i j => (h _ _).trans (hadj i j)⟩

theorem addEdge_hasInducedCycle_of_aut {G : SimpleGraph V} (φ : Aut G)
    {u v : V} {k : Nat} (h : (G.addEdge (φ.toFun u) (φ.toFun v)).HasInducedCycle k) :
    (G.addEdge u v).HasInducedCycle k :=
  h.mapIso (φ.mapAddEdge u v).symm

theorem addEdge_hasInducedCycle_of_aut_symm {G : SimpleGraph V} (φ : Aut G)
    {u v : V} {k : Nat} (h : (G.addEdge (φ.toFun v) (φ.toFun u)).HasInducedCycle k) :
    (G.addEdge u v).HasInducedCycle k :=
  addEdge_hasInducedCycle_of_aut φ ((HasInducedCycle.congrAdj (G.addEdge_comm _ _)).mp h)

theorem delEdge_hasInducedCycle_of_aut {G : SimpleGraph V} (φ : Aut G)
    {u v : V} {k : Nat} (h : (G.delEdge (φ.toFun u) (φ.toFun v)).HasInducedCycle k) :
    (G.delEdge u v).HasInducedCycle k :=
  h.mapIso (φ.mapDelEdge u v).symm

theorem delEdge_hasInducedCycle_of_aut_symm {G : SimpleGraph V} (φ : Aut G)
    {u v : V} {k : Nat} (h : (G.delEdge (φ.toFun v) (φ.toFun u)).HasInducedCycle k) :
    (G.delEdge u v).HasInducedCycle k :=
  delEdge_hasInducedCycle_of_aut φ ((HasInducedCycle.congrAdj (G.delEdge_comm _ _)).mp h)

/-- An induced `k`-path from `u` to `v` in `G`. -/
def IsInducedPath (G : SimpleGraph V) (k : Nat) (hk : k ≥ 3) (u v : V) (f : Fin k → V) : Prop :=
  f ⟨0, by omega⟩ = u ∧
  f ⟨k - 1, by omega⟩ = v ∧
  (∀ i j : Fin k, f i = f j → i = j) ∧
  (∀ i j : Fin k, G.adj (f i) (f j) ↔ pathAdj i j)

/-- A `k`-cycle in `G` whose unique chord is `u - v`, with `f 0 = u` and `f s = v`. -/
def IsChordedCycle (G : SimpleGraph V) (k s : Nat) (hk : k ≥ 4) (_hs1 : 2 ≤ s) (hs2 : s + 2 ≤ k)
    (u v : V) (f : Fin k → V) : Prop :=
  f ⟨0, by omega⟩ = u ∧
  f ⟨s, by omega⟩ = v ∧
  (∀ i j : Fin k, f i = f j → i = j) ∧
  (∀ i j : Fin k, G.adj (f i) (f j) ↔
    cycAdj k i j ∨ (i.val = 0 ∧ j.val = s) ∨ (i.val = s ∧ j.val = 0))

/-- Helper: `pathAdj` plus endpoints `{0, k-1}` equals `cycAdj k`. -/
theorem pathAdj_or_ends_iff_cycAdj {k : Nat} (hk : k ≥ 3) (i j : Fin k) :
    (pathAdj i j ∨ (i.val = 0 ∧ j.val = k - 1) ∨ (i.val = k - 1 ∧ j.val = 0)) ↔
    cycAdj k i j := by
  unfold pathAdj cycAdj
  have hi := i.isLt
  have hj := j.isLt
  constructor
  · intro h
    rcases h with (h | h) | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; rw [Nat.mod_eq_of_lt (by omega)]; exact h
    · right; rw [Nat.mod_eq_of_lt (by omega)]; exact h
    · right; have : j.val + 1 = k := by omega
      rw [this, Nat.mod_self]; exact h1.symm
    · left; have : i.val + 1 = k := by omega
      rw [this, Nat.mod_self]; exact h2.symm
  · intro h
    rcases h with h | h
    · by_cases hlt : i.val + 1 < k
      · rw [Nat.mod_eq_of_lt hlt] at h; exact Or.inl (Or.inl h)
      · have heq : i.val + 1 = k := by omega
        rw [heq, Nat.mod_self] at h
        exact Or.inr (Or.inr ⟨by omega, h.symm⟩)
    · by_cases hlt : j.val + 1 < k
      · rw [Nat.mod_eq_of_lt hlt] at h; exact Or.inl (Or.inr h)
      · have heq : j.val + 1 = k := by omega
        rw [heq, Nat.mod_self] at h
        exact Or.inr (Or.inl ⟨h.symm, by omega⟩)

/-- An induced `P_k` from `u` to `v` gives an induced `C_k` in `G + uv`. -/
theorem hasInducedCycle_addEdge_of_path {G : SimpleGraph V} {k : Nat} {hk : k ≥ 3} {u v : V}
    {f : Fin k → V} (hp : G.IsInducedPath k hk u v f) :
    (G.addEdge u v).HasInducedCycle k := by
  rcases hp with ⟨h0, hlast, hinj, hadj⟩
  refine ⟨f, hk, hinj, ?_⟩
  intro i j
  simp only [addEdge]
  rw [hadj i j]
  rw [← pathAdj_or_ends_iff_cycAdj hk i j]
  have hfi : ∀ a : Fin k, f a = u ↔ a.val = 0 := fun a => by
    constructor
    · intro h; rw [← h0] at h; exact congrArg Fin.val (hinj a ⟨0, by omega⟩ h)
    · intro h; have : a = ⟨0, by omega⟩ := Fin.ext h; rw [this]; exact h0
  have hfj : ∀ a : Fin k, f a = v ↔ a.val = k - 1 := fun a => by
    constructor
    · intro h; rw [← hlast] at h; exact congrArg Fin.val (hinj a ⟨k - 1, by omega⟩ h)
    · intro h; have : a = ⟨k - 1, by omega⟩ := Fin.ext h; rw [this]; exact hlast
  constructor
  · intro h
    rcases h with hp | ⟨_, ⟨hi, hj⟩ | ⟨hi, hj⟩⟩
    · exact Or.inl hp
    · exact Or.inr (Or.inl ⟨(hfi i).mp hi, (hfj j).mp hj⟩)
    · exact Or.inr (Or.inr ⟨(hfj i).mp hi, (hfi j).mp hj⟩)
  · intro h
    rcases h with hp | ⟨hi, hj⟩ | ⟨hi, hj⟩
    · exact Or.inl hp
    · right
      refine ⟨fun heq => by have := congrArg Fin.val (hinj i j heq); omega,
              Or.inl ⟨(hfi i).mpr hi, (hfj j).mpr hj⟩⟩
    · right
      refine ⟨fun heq => by have := congrArg Fin.val (hinj i j heq); omega,
              Or.inr ⟨(hfj i).mpr hi, (hfi j).mpr hj⟩⟩

/-- A `k`-cycle with unique chord `u - v` gives an induced `C_k` in `G - uv`. -/
theorem hasInducedCycle_delEdge_of_chorded {G : SimpleGraph V} {k s : Nat}
    {hk : k ≥ 4} {hs1 : 2 ≤ s} {hs2 : s + 2 ≤ k} {u v : V}
    {f : Fin k → V} (hc : G.IsChordedCycle k s hk hs1 hs2 u v f) :
    (G.delEdge u v).HasInducedCycle k := by
  rcases hc with ⟨h0, hs, hinj, hadj⟩
  refine ⟨f, by omega, hinj, ?_⟩
  intro i j
  simp only [delEdge]
  rw [hadj i j]
  have hfi : ∀ a : Fin k, f a = u ↔ a.val = 0 := fun a => by
    constructor
    · intro h; rw [← h0] at h; exact congrArg Fin.val (hinj a ⟨0, by omega⟩ h)
    · intro h; have : a = ⟨0, by omega⟩ := Fin.ext h; rw [this]; exact h0
  have hfj : ∀ a : Fin k, f a = v ↔ a.val = s := fun a => by
    constructor
    · intro h; rw [← hs] at h; exact congrArg Fin.val (hinj a ⟨s, by omega⟩ h)
    · intro h; have : a = ⟨s, by omega⟩ := Fin.ext h; rw [this]; exact hs
  constructor
  · rintro ⟨h | h, hne⟩
    · exact h
    · exfalso; apply hne
      rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · exact Or.inl ⟨(hfi i).mpr hi, (hfj j).mpr hj⟩
      · exact Or.inr ⟨(hfj i).mpr hi, (hfi j).mpr hj⟩
  · intro hcyc
    refine ⟨Or.inl hcyc, ?_⟩
    intro huv
    rcases huv with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have hi0 := (hfi i).mp hi
      have hjs := (hfj j).mp hj
      unfold cycAdj at hcyc
      rcases hcyc with h | h
      · rw [hi0, Nat.mod_eq_of_lt (by omega)] at h; omega
      · rw [hjs, Nat.mod_eq_of_lt (by omega)] at h; omega
    · have his := (hfj i).mp hi
      have hj0 := (hfi j).mp hj
      unfold cycAdj at hcyc
      rcases hcyc with h | h
      · rw [his, Nat.mod_eq_of_lt (by omega)] at h; omega
      · rw [hj0, Nat.mod_eq_of_lt (by omega)] at h; omega

/-- Helper: build an `IsInducedPath` from a `List V` of length `k`. -/
theorem isInducedPath_of_list {G : SimpleGraph V} {k : Nat} {u v : V} (l : List V)
    (hlen : l.length = k)
    (hk : k ≥ 3)
    (hhead : l[0]'(by omega) = u)
    (hlast : l[k - 1]'(by omega) = v)
    (hinj : ∀ i j : Fin k, l[i.val]'(by omega) = l[j.val]'(by omega) → i = j)
    (hadj : ∀ i j : Fin k, G.adj (l[i.val]'(by omega)) (l[j.val]'(by omega)) ↔ pathAdj i j) :
    G.IsInducedPath k hk u v (fun i => l[i.val]'(by omega)) :=
  ⟨hhead, hlast, hinj, hadj⟩

/-- Helper: build an `IsChordedCycle` from a `List V` of length `k`. -/
theorem isChordedCycle_of_list {G : SimpleGraph V} {k s : Nat} {u v : V} (l : List V)
    (hlen : l.length = k)
    (hk : k ≥ 4) (hs1 : 2 ≤ s) (hs2 : s + 2 ≤ k)
    (hhead : l[0]'(by omega) = u)
    (hs : l[s]'(by omega) = v)
    (hinj : ∀ i j : Fin k, l[i.val]'(by omega) = l[j.val]'(by omega) → i = j)
    (hadj : ∀ i j : Fin k, G.adj (l[i.val]'(by omega)) (l[j.val]'(by omega)) ↔
      cycAdj k i j ∨ (i.val = 0 ∧ j.val = s) ∨ (i.val = s ∧ j.val = 0)) :
    G.IsChordedCycle k s hk hs1 hs2 u v (fun i => l[i.val]'(by omega)) :=
  ⟨hhead, hs, hinj, hadj⟩

/-- Helper: symmetry lets us check `G.adj (f i) (f j) ↔ R i j` only for `i.val < j.val`
    (assuming `R` is symmetric and irreflexive). -/
theorem adj_iff_of_lt {G : SimpleGraph V} {k : Nat} {f : Fin k → V} {R : Fin k → Fin k → Prop}
    (hRsymm : ∀ {i j}, R i j → R j i)
    (hRirrefl : ∀ i, ¬ R i i)
    (h : ∀ i j : Fin k, i.val < j.val → (G.adj (f i) (f j) ↔ R i j)) :
    ∀ i j : Fin k, G.adj (f i) (f j) ↔ R i j := by
  intro i j
  rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
  · exact h i j hlt
  · have : i = j := Fin.ext heq
    subst this
    exact ⟨fun ha => (G.loopless _ ha).elim, fun hr => (hRirrefl _ hr).elim⟩
  · constructor
    · intro ha; exact hRsymm ((h j i hgt).mp (G.symm ha))
    · intro hr; exact G.symm ((h j i hgt).mpr (hRsymm hr))

/-- Helper: injectivity only needs checking for `i.val < j.val`. -/
theorem inj_of_lt {k : Nat} {f : Fin k → V}
    (h : ∀ i j : Fin k, i.val < j.val → f i ≠ f j) :
    ∀ i j : Fin k, f i = f j → i = j := by
  intro i j heq
  rcases Nat.lt_trichotomy i.val j.val with hlt | hval | hgt
  · exact (h i j hlt heq).elim
  · exact Fin.ext hval
  · exact (h j i hgt heq.symm).elim

/-- Concrete finite `C_k` check helper: if `G` has `adj` decidable, we can prove
    `IsInducedCycle` cleanly for small fixed `k` via `decide`. -/
theorem isInducedPath_of_lt {G : SimpleGraph V} {k : Nat} {u v : V} {f : Fin k → V}
    (hk : k ≥ 3)
    (h0 : f ⟨0, by omega⟩ = u)
    (hlast : f ⟨k - 1, by omega⟩ = v)
    (hinj : ∀ i j : Fin k, i.val < j.val → f i ≠ f j)
    (hadj : ∀ i j : Fin k, i.val < j.val → (G.adj (f i) (f j) ↔ i.val + 1 = j.val)) :
    G.IsInducedPath k hk u v f := by
  refine ⟨h0, hlast, inj_of_lt hinj, ?_⟩
  refine adj_iff_of_lt pathAdj_symm (fun i h => by unfold pathAdj at h; omega) ?_
  intro i j hlt
  rw [hadj i j hlt]
  unfold pathAdj
  omega

theorem isChordedCycle_of_lt {G : SimpleGraph V} {k s : Nat} {u v : V} {f : Fin k → V}
    (hk : k ≥ 4) (hs1 : 2 ≤ s) (hs2 : s + 2 ≤ k)
    (h0 : f ⟨0, by omega⟩ = u)
    (hs : f ⟨s, by omega⟩ = v)
    (hinj : ∀ i j : Fin k, i.val < j.val → f i ≠ f j)
    (hadj : ∀ i j : Fin k, i.val < j.val → (G.adj (f i) (f j) ↔
      i.val + 1 = j.val ∨ (i.val = 0 ∧ j.val = k - 1) ∨ (i.val = 0 ∧ j.val = s))) :
    G.IsChordedCycle k s hk hs1 hs2 u v f := by
  refine ⟨h0, hs, inj_of_lt hinj, ?_⟩
  refine adj_iff_of_lt
    (fun {i j} h => by
      rcases h with h | h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr ⟨h.2, h.1⟩)
      · exact Or.inr (Or.inl ⟨h.2, h.1⟩))
    (fun i h => by
      rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact cycAdj_irrefl (by omega) i h
      · omega
      · omega)
    ?_
  intro i j hlt
  rw [hadj i j hlt]
  rw [← pathAdj_or_ends_iff_cycAdj (by omega) i j]
  unfold pathAdj
  omega

end SimpleGraph

end IndSat
