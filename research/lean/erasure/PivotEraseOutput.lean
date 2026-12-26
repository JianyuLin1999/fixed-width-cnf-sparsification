import PivotEraseInput

/-!
# Recovering a long difference from an observed vertex
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

variable [DecidableEq V]

def observed (G : Graph V) (Y : Finset V) (d : Record V) : Prop :=
  d.2.2.erase d.1 ⊆ Y ∧ valid G d.2.1 d.2.2 (Y \ d.2.1)

theorem target_value (hd : (i,F,E) ∈ records W G k) (Y : Finset V) :
    target G (i,F,E) Y = if observed G Y (i,F,E) then 1 else 0 := by
  obtain ⟨_,_,_,hi,_⟩ := record_iff.mp hd
  simp only [target,pinned,test,observed]
  by_cases he : E.erase i ⊆ Y
  · have hu : E \ F ⊆ Y \ F := by
      intro j hj
      obtain ⟨hE,hF⟩ := mem_sdiff.mp hj
      exact mem_sdiff.mpr ⟨he (mem_erase.mpr ⟨fun h => hF (h ▸ hi),hE⟩),hF⟩
    simp [he,union_eq_right.mpr hu]
  simp [he]

theorem observed.block (ht : Frontier W K G k) (hk : IdealOn W K)
    (hd : (i,F,E) ∈ records W G k) (ho : observed G Y (i,F,E)) :
    i ∈ boundary W K Y ∧ E ⊆ insert i Y := by
  obtain ⟨hi,_,he,hF,hE,_⟩ := record_iff.mp hd
  have hu : E ⊆ insert i Y := by
    rw [←insert_erase (hE hF)]
    exact insert_subset_insert i ho.1
  exact ⟨mem_filter.mpr ⟨hi,fun h => ht.illegal _ he (hk.lower hu h)⟩,hu⟩

theorem observed.subset (hd : (i,F,E) ∈ records W G k) (ho : observed G Y (i,F,E))
    (hu : U ∈ G) (hs : U ⊆ insert i Y) : F ⊆ U := by
  obtain ⟨_,_,_,hi,_⟩ := record_iff.mp hd
  apply ho.2.1 _ hu
  intro j hj
  by_cases hj' : j ∈ F
  · exact mem_union_right _ hj'
  have hn : j ≠ i := fun he => hj' (he ▸ hi)
  exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_insert.mp (hs hj)).resolve_left hn,hj'⟩)

theorem observed.rest (hd : (i,F,E) ∈ records W G k)
    (ho : observed G Y (i,F,E)) : E \ F ⊆ Y \ F := by
  have hi := (record_iff.mp hd).2.2.2.1
  intro j hj
  obtain ⟨hE,hF⟩ := mem_sdiff.mp hj
  exact mem_sdiff.mpr ⟨ho.1 (mem_erase.mpr ⟨fun h => hF (h ▸ hi),hE⟩),hF⟩

end
end Flagship.Containers.Routing.Erasure
