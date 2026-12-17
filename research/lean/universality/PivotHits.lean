import PivotTiles

/-!
# Paying only for blocks meeting the exceptional set
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

variable {M N R : Host n}


def hits (M : Host n) (U : Finset (Fin n)) :=
  M.filter (fun S => ∃ v ∈ S, v ∈ U)

theorem hits_size (hr : Rows M d) (T : Finset (Fin n)) :
    (hits M T).card ≤ T.card := by
  let A := fun v => M.filter (fun S => v ∈ S)
  have ha : hits M T ⊆ T.biUnion A := by
    intro E he
    obtain ⟨h,v,hv,ht⟩ := mem_filter.mp he
    exact mem_biUnion.mpr ⟨v,ht,mem_filter.mpr ⟨h,hv⟩⟩
  have h (v) (_ : v ∈ T) : (A v).card ≤ 1 := by
    apply card_le_one.mpr
    intro S hs T ht
    exact hr.2 _ (mem_filter.mp hs).1 _ (mem_filter.mp ht).1 v
      (mem_filter.mp hs).2 (mem_filter.mp ht).2
  simpa using (card_le_card ha).trans (card_biUnion_le_card_mul T A 1 h)

theorem hits_cover (hh : Disjoint (holes M) U) : U ⊆ vertices (hits M U) := by
  intro v hv
  have hm : v ∈ vertices M := by
    by_contra hh'
    exact disjoint_left.mp hh (mem_sdiff.mpr ⟨mem_univ _,hh'⟩) hv
  obtain ⟨E,he,h⟩ := mem_biUnion.mp hm
  exact supported (mem_filter.mpr ⟨he,v,h,hv⟩) h

theorem leftover_disjoint (hs : R ⊆ M \ hits M T) : Disjoint (vertices R) T := by
  refine disjoint_left.mpr fun v hv ht => ?_
  obtain ⟨E,he,h⟩ := mem_biUnion.mp hv
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp (hs he)
  exact h₂ (mem_filter.mpr ⟨h₁,v,h,ht⟩)

theorem missing_bound (h : R ⊆ M) (N : Host n) :
    (holes (R ∪ N) \ holes M).card + (holes M).card ≤
      (holes (R ∪ N)).card + (vertices N).card := by
  have ha : holes M \ holes (R ∪ N) ⊆ vertices N := by
    intro v hv
    have h₁ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).2
    have h₂ : v ∈ vertices (R ∪ N) := by
      by_contra hx
      exact (mem_sdiff.mp hv).2 (mem_sdiff.mpr ⟨mem_univ _,hx⟩)
    rw [union_vertices] at h₂
    rcases mem_union.mp h₂ with hv|hv
    · exact (h₁ (biUnion_subset_biUnion_of_subset_left id h hv)).elim
    exact hv
  have hu := card_sdiff_add_card_inter (holes M) (holes (R ∪ N))
  rw [inter_comm] at hu
  have := card_sdiff_add_card_inter (holes (R ∪ N)) (holes M)
  have := card_le_card ha
  omega

end
end Flagship.Containers.Routing.Universality.Pivot
