import LeafRate

/-!
# Independence via missed positions in the copied blocks
-/
namespace Flagship.Containers.Routing.Leaves
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {H A B : Graph V}
variable {h k m n r s : ℕ} {d b x z p q t : ℝ}


open Sprinkle Universality

theorem missed [Fintype V] (D : Finset V) (p : ℝ) :
    coin univ p (fun I => mark (D ⊆ Iᶜ)) = (1-p)^D.card := by
  rw [← coin_subset (subset_univ D) (1-p)]
  unfold coin
  refine sum_bij' (fun I _ => Iᶜ) (fun I _ => Iᶜ) ?_ ?_ ?_ ?_ ?_
  · intro I _; exact mem_powerset.mpr (subset_univ _)
  · intro I _; exact mem_powerset.mpr (subset_univ _)
  · intro I _; exact compl_compl _
  · intro I _; exact compl_compl _
  intro I _
  simp only [card_compl,card_univ,sub_sub_cancel,Nat.sub_sub_self (card_le_univ I)]
  rw [mul_comm (p^_)]

abbrev State (s n : ℕ) := Fin n → Finset (Slot s)

def outside (a : State s n) : Finset (Board s n) :=
  univ.filter fun v => remove (a v.2) v.1

theorem outside_hits (a : State s n) :
    ∀ E ∈ stock s n, ∃ v ∈ outside a, v ∈ E := by
  intro E he
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp he
  obtain ⟨F,hf,rfl⟩ := mem_image.mp hj
  obtain ⟨S,hS,rfl⟩ := in_block.mp hf
  by_cases h : S ⊆ a j
  · exact ⟨(Sum.inr S,j),mem_filter.mpr ⟨mem_univ _,hS,h⟩,
      in_copy.mpr ⟨mem_insert_self _ _,rfl⟩⟩
  obtain ⟨v,hv,hv'⟩ := not_subset.mp h
  exact ⟨(Sum.inl v,j),mem_filter.mpr ⟨mem_univ _,hv'⟩,
    in_copy.mpr ⟨mem_insert_of_mem (mem_image_of_mem _ hv),rfl⟩⟩

theorem outside_size (hs : 0 < s) (a : State s n) :
    n*(s+1) ≤ (outside a).card := by
  have h := pay_points (stock_heavy hs n) zero_le_one _ (outside_hits a)
  rw [mul_one] at h
  exact_mod_cast h

theorem outside_missed (hm : 0 < m) (I : Finset (Point s n m))
    (hi : Legal (garden s n m) I) :
    ∃ a : State s n, outside a ×ˢ (univ : Finset (Fin m)) ⊆ Iᶜ := by
  have hb := (blow_legal I hm).mp (show Legal (blow (stock s n) m) I from hi)
  let a : State s n := fun j => univ.filter fun i => (Sum.inl i,j) ∈ downstairs I
  refine ⟨a,?_⟩
  rintro ⟨⟨w,j⟩,l⟩ h
  have hv : remove (a j) w := (mem_filter.mp (mem_product.mp h).1).2
  apply mem_compl.mpr
  intro hw
  have hh : (w,j) ∈ downstairs I := mem_image_of_mem Prod.fst hw
  rcases w with v|S
  · exact hv (mem_filter.mpr ⟨mem_univ v,hh⟩)
  obtain ⟨hc,ha⟩ := (show S.card = s ∧ S ⊆ a j from hv)
  refine hb (line j (row S)) (mem_biUnion.mpr ⟨j,mem_univ _,
    mem_image_of_mem _ (in_block.mpr ⟨S,hc,rfl⟩)⟩) ?_
  rintro ⟨w,k⟩ hk
  obtain ⟨hw,rfl⟩ := (show w ∈ row S ∧ j = k from in_copy.mp hk)
  rcases mem_insert.mp hw with rfl|hw
  · exact hh
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
  exact (mem_filter.mp (ha hv)).2

end
end Flagship.Containers.Routing.Leaves
