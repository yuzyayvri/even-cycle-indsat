/-
  Main Theorem: Complete characterization of C_{2t}-induced-saturation
  for the generalized Choi block-ring graphs G_m (n = 4m, 5-regular)
  for ALL even cycles C_{2t} with t ≥ 4.

  Citing Choi (arXiv:2608.24202) for the base m = 2q construction.
  Zero Mathlib dependencies, zero `sorry`, zero custom axioms.
-/

import GmFree
import GmCerts
import GmAddSat
import GmSmallRing

namespace IndSat.Gm

/-- **Main Theorem.** For every `t ≥ 4` and `m ≥ 3`, the 5-regular graph `G_m`
    on `4m` vertices is `C_{2t}`-induced-saturated if and only if
    `t + 1 ≤ m ≤ 4t - 1` and NOT `(m ≤ 2t ∧ m ≡ 2t (mod 3))`. -/
theorem gm_induced_saturated_iff (t m : Nat) (ht : t ≥ 4) (hm : m ≥ 3) :
    (Gm m hm).IsInducedSaturated (2 * t) ↔
      t + 1 ≤ m ∧ m ≤ 4 * t - 1 ∧ ¬(m ≤ 2 * t ∧ m % 3 = (2 * t) % 3) := by
  constructor
  · intro ⟨hfree, hadd, _⟩
    refine ⟨?_, ?_, ?_⟩
    · -- Necessity of `t + 1 ≤ m`
      by_cases hlt : m ≤ t - 1
      · exfalso
        have hne : mkV m hm 0 false false ≠ mkV m hm 0 true true :=
          fun h => Bool.false_ne_true ((mkV_eq_iff hm _ _ _ _ _ _).mp h).2.1
        have hnad : ¬ (Gm m hm).adj (mkV m hm 0 false false) (mkV m hm 0 true true) := by
          rw [adj_mkV_iff hm]; simp only [Nat.zero_mod]
          rintro (⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
          · exact Bool.false_ne_true h.symm
          · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
        exact not_addSat_of_lt_t ht hm hlt (hadd _ _ hne hnad)
      · by_cases heq : m = t
        · exfalso; exact hfree (by subst heq; exact hasInducedCycle_two_m hm)
        · omega
    · -- Necessity of `m ≤ 4 * t - 1`
      by_cases hge : m ≥ 4 * t
      · exfalso
        exact not_addSat_of_ge_four_t ht hm hge
          (hadd _ _ (mkV_ne_of_lt hm (by omega) (by omega) (Or.inl (by omega)))
            (by rw [adj_mkV_lt_iff hm (by omega) (by omega)]
                rintro (⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
                · omega
                · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
                · rw [Nat.mod_eq_of_lt (by omega)] at h; omega))
      · omega
    · -- Necessity of `¬(m ≤ 2 * t ∧ m % 3 = (2 * t) % 3)`
      rintro ⟨hle, hmod⟩
      apply hfree
      apply (hasInducedCycle_iff hm ht).mpr
      right
      refine ⟨?_, hle, hmod⟩
      by_cases hlt : m ≤ t - 1
      · exfalso
        have hne : mkV m hm 0 false false ≠ mkV m hm 0 true true :=
          fun h => Bool.false_ne_true ((mkV_eq_iff hm _ _ _ _ _ _).mp h).2.1
        have hnad : ¬ (Gm m hm).adj (mkV m hm 0 false false) (mkV m hm 0 true true) := by
          rw [adj_mkV_iff hm]; simp only [Nat.zero_mod]
          rintro (⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
          · exact Bool.false_ne_true h.symm
          · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
        exact not_addSat_of_lt_t ht hm hlt (hadd _ _ hne hnad)
      · omega
  · rintro ⟨hlo, hhi, hforb⟩
    refine isInducedSaturated_of_orbits m hm (2 * t) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · -- `C_{2t}`-free (Proposition 3.4)
      intro hcyc
      rcases (hasInducedCycle_iff hm ht).mp hcyc with heq | ⟨_, hle, hmod⟩
      · omega
      · exact hforb ⟨hle, hmod⟩
    · exact delSat_M ht hlo
    · exact delSat_C ht hlo
    · exact addSat_010 ht hlo
    · exact addSat_011 ht hlo
    · exact addSat_110 ht hlo
    · intro d hd1 hd2
      exact addSat_d ht hlo hhi hforb hd1 hd2

/-- **Corollary (Choi, arXiv:2608.24202):**
    For every `q ≥ 3`, `G_{2q}` (`n = 8q`) is `C_{2(q+1)}`-induced-saturated. -/
theorem choi_gm_corollary (q : Nat) (hq : q ≥ 3) :
    (Gm (2 * q) (by omega)).IsInducedSaturated (2 * (q + 1)) := by
  exact (gm_induced_saturated_iff (q + 1) (2 * q) (by omega) (by omega)).mpr
    ⟨by omega, by omega, by omega⟩

/-- **Corollary (Improved upper bound on `ind-sat(C_{2t})`):**
    For every `t ≥ 4`, there exists a `C_{2t}`-induced-saturated graph `G_m`
    with `4m ≤ 4t + 4` when `t ≢ 1 (mod 3)` and `4m ≤ 4t + 8` when `t ≡ 1 (mod 3)`. -/
theorem exists_indsat_even_cycle_le (t : Nat) (ht : t ≥ 4) :
    ∃ m (hm : m ≥ 3), (Gm m hm).IsInducedSaturated (2 * t) ∧
      4 * m ≤ if t % 3 = 1 then 4 * t + 8 else 4 * t + 4 := by
  by_cases h1 : t % 3 = 1
  · refine ⟨t + 2, by omega, ?_, by simp [h1]; omega⟩
    exact (gm_induced_saturated_iff t (t + 2) ht (by omega)).mpr
      ⟨by omega, by omega, by omega⟩
  · refine ⟨t + 1, by omega, ?_, by simp [h1]; omega⟩
    exact (gm_induced_saturated_iff t (t + 1) ht (by omega)).mpr
      ⟨by omega, by omega, by omega⟩

end IndSat.Gm

#print axioms IndSat.Gm.gm_induced_saturated_iff
#print axioms IndSat.Gm.choi_gm_corollary
#print axioms IndSat.Gm.exists_indsat_even_cycle_le
