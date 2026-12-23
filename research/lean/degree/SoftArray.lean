import SoftPorts

/-!
# Pair codegrees in the array and a bound on the number of copies used
-/
namespace Flagship.Containers.Routing.Soft.Families
open Finset Function Fragments Shadow Pivotal Traces
open scoped Classical
noncomputable section
variable {V U : Type} [DecidableEq V] [DecidableEq U] {H A C G : Graph V}
variable {W X Y Z E F S T P R D : Finset V} {v : V}
variable {a b t x q u c y w δ : ℝ} {k n m d r l : ℕ}
variable [Fintype V] {i j : Index l}

theorem member (he : E ∈ H) (i : Index l) : entry i E ∈ array H l :=
  mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ he⟩)

theorem center_size (hl : 9 ≤ l) : 9 ≤ (center V l).card := by
  rw [card_center]
  exact hl.trans (Nat.le_mul_of_pos_left _ (by have := Fintype.card_pos (α:=Finset V); positivity))

theorem array_twin (ht : Twin H) (hl : 9 ≤ l) : Twin (array H l) := by
  have hs : Twin (body H l) := by
    refine merge (I:=(univ : Finset (Index l))) (fun i _ => (patch H i).twin ht) ?_
    intro i _ j _ hn P hp Q hq
    obtain ⟨E,_,rfl⟩ := mem_image.mp hp
    obtain ⟨F,_,rfl⟩ := mem_image.mp hq
    exact separate hn E F
  apply attach hs (center_size hl)
  · intro P hp
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hp
    obtain ⟨E,_,rfl⟩ := mem_image.mp h
    rw [on_center,card_pair (by simp [left,right])]
  · intro P hp Q hq h
    obtain ⟨i,_,h₁⟩ := mem_biUnion.mp hp
    obtain ⟨j,_,h₂⟩ := mem_biUnion.mp hq
    obtain ⟨E,_,rfl⟩ := mem_image.mp h₁
    obtain ⟨F,_,rfl⟩ := mem_image.mp h₂
    obtain ⟨rfl,rfl⟩ := decode h
    rfl

def touched (H : Graph V) (B : Graph (Site V l)) :=
  univ.filter fun i : Index l => (pull H (entry i) B).Nonempty

theorem use_bound {B : Graph (Site V l)}
    (hl : 9 ≤ l) (hb : Limited B q b) (hc : center V l ∈ B)
    (H : Graph V) :
    (touched H B).card * q^(Fintype.card V + 2) ≤ b*(center V l).card := by
  have h (i) (hi : i ∈ touched H B) : ∃ E, E ∈ H ∧ entry i E ∈ B := by
    obtain ⟨E,h⟩ := (mem_filter.mp hi).2
    exact ⟨E,mem_filter.mp h⟩
  choose! g _ hg using h
  let f (i) := entry i (g i)
  have hf : Injective f := fun _ _ he => (decode (congrArg (fun S => center V l ∩ S) he)).1
  rw [←card_image_of_injective _ hf]
  refine hb _ hc _ _ ?_
  intro Y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  have hm : (center V l ∩ f i).card = 2 := by
    rw [show f i = entry i (g i) from rfl,on_center,card_pair (by simp [left,right])]
  refine ⟨hg i hi,?_,hm.ge,?_⟩
  · intro he
    rw [←he,inter_self] at hm
    have := center_size (V:=V) hl
    omega
  rw [show f i = entry i (g i) from rfl,length]
  exact Nat.add_le_add_right (card_le_univ _) _

end
end Flagship.Containers.Routing.Soft.Families
