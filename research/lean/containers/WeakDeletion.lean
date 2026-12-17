import GapTest

/-!
# Deleting a whole link member instead of any prescribed coordinate
-/
namespace Flagship.Containers.Test
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {V : Type*} {r d i j k m n : ℕ} {a b p u x η : ℝ}

variable [Fintype V] [DecidableEq V] {G : Graph V} {A F E E' D : Finset V}


def Opens (G : Graph V) (A E Y : Finset V) :=
  Legal G Y ∧ E \ A ⊆ Y ∧ Legal G ((Y \ (E \ A)) ∪ A)

def count (G : Graph V) (A : Finset V) (d : ℕ) (Y : Finset V) :=
  ∑ E ∈ link G A d, mark (Opens G A E Y)

omit [Fintype V] in
theorem Opens.forces {Y : Finset V} (h : Opens G A E Y) (he : E ∈ G) :
    ¬ Legal G (Y ∪ A) := by
  intro hh
  apply hh E he
  intro v hv
  by_cases ha : v ∈ A
  · exact mem_union_right _ ha
  exact mem_union_left _ (h.2.1 (mem_sdiff.mpr ⟨hv,ha⟩))

omit [Fintype V] in
theorem Opens.meet {Y : Finset V} (h : Opens G A E Y) (he : E' ∈ G)
    (hy : E' \ A ⊆ Y) : ((E \ A) ∩ (E' \ A)).Nonempty := by
  by_contra hn
  apply h.2.2 E' he
  intro v hv
  by_cases ha : v ∈ A
  · exact mem_union_right _ ha
  have hi := mem_sdiff.mpr ⟨hv,ha⟩
  exact mem_union_left _ (mem_sdiff.mpr ⟨hy hi,fun h' => hn ⟨v,mem_inter.mpr ⟨h',hi⟩⟩⟩)

theorem Good.hit (h : Good G r p a) (ha : A.Nonempty)
    (hd : 0 < d) (he : E ∈ link G A d) :
    gap r a * p^d ≤ avg (mu p G) (fun Y => mark (Opens G A E Y)) := by
  have h₀ := pos h.pp h.ps h.no_empty
  have h₁ (Y : Finset V) :
      1 ≤ mark (Opens G A E (Y ∪ (E \ A))) + mark (¬ Legal G (Y ∪ A)) +
        mark (¬ Legal G (Y ∪ (E \ A))) := by
    by_cases ht : Legal G (Y ∪ A)
    · by_cases hs : Legal G (Y ∪ (E \ A))
      · have hw : Opens G A E (Y ∪ (E \ A)) := by
          refine ⟨hs,subset_union_right,ht.mono (union_subset (Subset.trans ?_ subset_union_left) subset_union_right)⟩
          intro v hv
          obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
          exact (mem_union.mp hv).resolve_right hv'
        simp [hw,ht,hs]
      rw [mark_true hs]
      exact le_add_of_nonneg_left (add_nonneg (mark_nonneg _) (mark_nonneg _))
    rw [mark_true ht]
    exact (le_add_of_nonneg_left (mark_nonneg _)).trans (le_add_of_nonneg_right (mark_nonneg _))
  have h₂ := avg_mono h₀ h₁
  rw [avg_const (mu_total h.pp h.ps h.no_empty),avg_add,avg_add] at h₂
  rw [pin h.pp h.ps h.no_empty (E \ A) (Opens G A E)
    (fun _ ho => ⟨ho.2.1,ho.1⟩),diff_size he,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (pow_pos h.pp _).le
  have ht := h.separated ha hd he
  unfold deficit at ht
  linarith only [ht,h₂]

theorem Good.first (h : Good G r p a) (ha : A.Nonempty) (hd : 0 < d) :
    gap r a * load G p A d ≤ avg (mu p G) (count G A d) := by
  unfold count
  rw [avg_sum _ _ (fun E Y => mark (Opens G A E Y))]
  exact le_trans (le_of_eq (by simp [load];ring :
      _ = ∑ _E ∈ link G A d, gap r a * p^d)) (sum_le_sum (fun _ he => h.hit ha hd he))

end
end Flagship.Containers.Test
