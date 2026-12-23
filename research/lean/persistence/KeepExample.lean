import KeepStrict

/-!
# Two full rows meeting at one vertex
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

theorem overlap (hk : 0 < k) (he : E.card = k+1) (hf : F.card = k+1)
    (hi : E ∩ F = {u}) :
    linear {E,F} ∧ fork {E,F} (E ∪ F) := by
  have hx : ∀ x ∈ E, x ∈ F → x = u := fun x h h' =>
    mem_singleton.mp (hi ▸ (show x ∈ E ∩ F from mem_inter.mpr ⟨h,h'⟩))
  constructor
  · intro A ha B hb hn x hx' hx'' y hy' hy''
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact absurd rfl hn
    · exact (hx y hy' hy'').trans (hx x hx' hx'').symm
    · exact (hx y hy'' hy').trans (hx x hx'' hx').symm
    exact absurd rfl hn
  have hu : u ∈ E ∩ F := hi.symm ▸ mem_singleton_self _
  have hd : ¬Legal {E,F} (E ∪ F) := fun h => h _ (mem_insert_self ..) subset_union_left
  have hc : u ∈ core {E,F} (E ∪ F) := by
    refine mem_filter.mpr ⟨mem_union_left _ (mem_inter.mp hu).1,hd,fun A ha _ => ?_⟩
    rcases mem_insert.mp ha with rfl|h
    · exact (mem_inter.mp hu).1
    exact (mem_singleton.mp h).symm ▸ (mem_inter.mp hu).2
  have hs : core {E,F} (E ∪ F) ⊆ {u} := by
    rw [←hi]
    exact subset_inter (core_inside (mem_insert_self ..) subset_union_left)
      (core_inside (mem_insert_of_mem (mem_singleton_self ..)) subset_union_right)
  apply fork_iff.mpr
  intro hr
  apply hr (E ∪ F) (Subset.refl _) ⟨⟨u,hc⟩,?_⟩
  intro A ha ht
  have hm := card_le_card (ht.trans hs)
  rw [card_singleton] at hm
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl <;> omega

end
end Flagship.Containers.Routing.Persistence
