import HubBlocks

/-!
# An almost minimal collection of edges through a common vertex
-/
namespace Flagship.Containers.Routing.Hub
open Finset Function Fragments
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [DecidableEq V] {H A G : Graph V} {W U E S T B : Finset V}
variable {m r l : ℕ} {a q c x κ : ℝ}

structure Centered (H : Graph V) (W : Finset V) (r l : ℕ) : Prop where
  based : Based H W
  uniform : ∀ E ∈ H, E.card = r
  center : ∃ z ∈ W, ∀ y ∈ W, y ≠ z → ∃! E, E ∈ H ∧ z ∈ E ∧ y ∈ E
  sparse : l * (r-1) * H.card ≤ (l+1) * (W.card-1)

variable [Fintype V] {i j : Fin r} {v : V}

def petal (v : V) (j : Fin r) (u : V) : Finset (V × Fin r) :=
  insert (v,j) ({u} ×ˢ univ.erase j)

def field (v : V) (j : Fin r) : Finset (V × Fin r) :=
  insert (v,j) (univ ×ˢ univ.erase j)

def attach (H : Graph V) (v : V) (i j : Fin r) : Graph (V × Fin r) :=
  sheet i H ∪ univ.image (petal v j)

theorem field_size (v : V) (j : Fin r) :
    (field v j).card = Fintype.card V * (r-1) + 1 := by
  simp [field,card_insert_of_notMem,card_erase_of_mem]

omit [Fintype V] in
theorem petal_size (v : V) (j : Fin r) (u : V) : (petal v j u).card = r := by
  have h : 0 < r := (Nat.zero_le _).trans_lt j.isLt
  have hn : (v,j) ∉ ({u} ×ˢ univ.erase j : Finset (V × Fin r)) :=
    fun ha => (mem_erase.mp (mem_product.mp ha).2).1 rfl
  rw [petal,card_insert_of_notMem hn,card_product,card_singleton,one_mul,
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,Nat.sub_add_cancel h]

theorem line_field (h : i ≠ j) (W : Finset V) (v : V) : line i W ⊆ field v j := by
  intro y hy
  exact mem_insert_of_mem (mem_product.mpr ⟨mem_univ _,
    mem_erase.mpr ⟨(in_copy.mp hy).2 ▸ h,mem_univ _⟩⟩)

omit [Fintype V] in
theorem omit_center (h : i ≠ j) (W : Finset V) (v : V) : (v,j) ∉ line i W :=
  fun he => h (in_copy.mp he).2

theorem attachment_size (hc : l * H.card ≤ Fintype.card V) (v : V) (i j : Fin r) :
    l * (r-1) * (attach H v i j).card ≤ (l+1) * ((field v j).card-1) := by
  have h : (attach H v i j).card ≤ H.card + Fintype.card V := by
    refine (card_union_le _ _).trans (Nat.add_le_add card_image_le ?_)
    exact card_image_le.trans_eq card_univ
  have hu := Nat.mul_le_mul_left l h
  rw [mul_add] at hu
  rw [field_size,Nat.add_sub_cancel]
  calc
    _ = l * (attach H v i j).card * (r-1) := by ring
    _ ≤ (Fintype.card V + l * Fintype.card V) * (r-1) :=
      Nat.mul_le_mul_right _ (hu.trans (Nat.add_le_add_right hc _))
    _ = _ := by ring

end
end Flagship.Containers.Routing.Hub
