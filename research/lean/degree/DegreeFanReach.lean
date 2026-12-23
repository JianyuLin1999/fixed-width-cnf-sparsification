import DegreeFan

/-!
# Every vertex belongs to an edge meeting one fixed transversal
-/
namespace Flagship.Containers.Routing.Degree
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {W T : Finset V}
variable {m k : ℕ} {z : Fin m} {p a : ℝ}

theorem fan_copy (T : Finset V) (z : Fin m) (f : V → Fin m) :
    copy W f ∈ fan W T z :=
  mem_union_left _ (in_blow.mpr ⟨W,mem_singleton_self _,f,rfl⟩)

theorem fan_reach (hs : T ⊆ W) (ht : T.Nonempty) (hw : 2 ≤ W.card) (z : Fin m) :
    ∃ C ∈ fan W T z, ∀ y, ∃ E ∈ fan W T z, y ∈ E ∧ (E ∩ C).Nonempty := by
  refine ⟨copy W (fun _ => z),fan_copy _ _ _,?_⟩
  rintro ⟨v,i⟩
  by_cases hv : v ∈ W
  · obtain ⟨u,hu,h⟩ := exists_mem_ne (show 1 < W.card from hw) v
    let f : V → Fin m := fun w => if w = v then i else z
    refine ⟨_,fan_copy T z f,in_copy.mpr ⟨hv,if_pos rfl⟩,(u,z),?_⟩
    exact mem_inter.mpr ⟨in_copy.mpr ⟨hu,if_neg h⟩,in_copy.mpr ⟨hu,rfl⟩⟩
  obtain ⟨u,hu⟩ := ht
  have he : arm T z v ∈ fan W T z :=
    mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ _,hv⟩))
  refine ⟨_,he,mem_union_right _ (mem_product.mpr ⟨mem_singleton_self _,mem_univ _⟩),
    (u,z),?_⟩
  exact mem_inter.mpr ⟨mem_union_left _ (in_copy.mpr ⟨hu,rfl⟩),
    in_copy.mpr ⟨hs hu,rfl⟩⟩

theorem fan_row (hs : T ⊆ W) (ht : T.Nonempty) (z : Fin m) :
    ∃ G, Covers G (fan W T z) ∧ bill (1/m) G = 1 := by
  obtain ⟨v,hv⟩ := ht
  let f := fun i : Fin m => ({(v,i)} : Finset (V × Fin m))
  have hi : Injective f := by intro i j h; simpa [f] using h
  refine ⟨univ.image f,⟨?_,?_⟩,?_⟩
  · intro E hE
    rcases mem_union.mp hE with h|h
    · obtain ⟨R,hR,b,rfl⟩ := in_blow.mp h
      rw [mem_singleton.mp hR]
      exact ⟨_,mem_image_of_mem f (mem_univ (b v)),singleton_subset_iff.mpr
        (in_copy.mpr ⟨hs hv,rfl⟩)⟩
    obtain ⟨u,_,rfl⟩ := mem_image.mp h
    exact ⟨_,mem_image_of_mem f (mem_univ z),singleton_subset_iff.mpr
      (mem_union_left _ (in_copy.mpr ⟨hv,rfl⟩))⟩
  · intro E h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact ⟨singleton_nonempty _,_,fan_copy T z (fun _ => i),
      singleton_subset_iff.mpr (in_copy.mpr ⟨hs hv,rfl⟩)⟩
  rw [bill_sum,sum_image hi.injOn]
  simp [f,(Nat.zero_le _ |>.trans_lt z.isLt).ne']

end
end Flagship.Containers.Routing.Degree
