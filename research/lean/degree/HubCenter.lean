import HubPetals

/-!
# A uniform system in which every vertex shares a unique edge with the center
-/
namespace Flagship.Containers.Routing.Hub
open Finset Function Fragments
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [DecidableEq V] {H A G : Graph V} {W U E S T B : Finset V}
variable {m r l : ℕ} {a q c x κ : ℝ}
variable [Fintype V] {i j : Fin r} {v : V}

theorem joined (h : i ≠ j) (v : V) (H : Graph V) :
    ∃ z ∈ field v j, ∀ y ∈ field v j, y ≠ z →
      ∃! E, E ∈ attach H v i j ∧ z ∈ E ∧ y ∈ E := by
  refine ⟨(v,j),mem_insert_self _ _,?_⟩
  intro y hy hn
  have hy' := mem_product.mp ((mem_insert.mp hy).resolve_left hn)
  refine ⟨petal v j y.1,⟨mem_union_right _ (mem_image_of_mem _ (mem_univ _)),
    mem_insert_self _ _,mem_insert_of_mem (mem_product.mpr
      ⟨mem_singleton_self _,hy'.2⟩)⟩,?_⟩
  rintro E ⟨hE,hz,he⟩
  rcases mem_union.mp hE with h₁|h₁
  · obtain ⟨T,_,rfl⟩ := mem_image.mp h₁
    exact (omit_center h T v hz).elim
  obtain ⟨u,_,rfl⟩ := mem_image.mp h₁
  have heq : y.1 = u :=
    mem_singleton.mp (mem_product.mp ((mem_insert.mp he).resolve_left hn)).1
  rw [heq]

theorem centered (h : i ≠ j) (v : V) (hb : Based H W) (hr : ∀ E ∈ H, E.card = r)
    (hc : l * H.card ≤ Fintype.card V) :
    Centered (attach H v i j) (field v j) r l := by
  refine ⟨?_,?_,joined h v H,attachment_size hc v i j⟩
  · intro E hE
    rcases mem_union.mp hE with h₁|h₁
    · obtain ⟨T,ht,rfl⟩ := mem_image.mp h₁
      exact ⟨(hb T ht).1.image _,line_field h _ _⟩
    obtain ⟨u,_,rfl⟩ := mem_image.mp h₁
    exact ⟨insert_nonempty _ _,insert_subset_insert _
      (product_subset_product (subset_univ _) Subset.rfl)⟩
  intro E hE
  rcases mem_union.mp hE with h₁|h₁
  · obtain ⟨T,ht,rfl⟩ := mem_image.mp h₁
    exact (count_copy _ _).trans (hr T ht)
  obtain ⟨u,_,rfl⟩ := mem_image.mp h₁
  exact petal_size _ _ _

end
end Flagship.Containers.Routing.Hub
