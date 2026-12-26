import RepairDifference

/-!
# Edge prices missing from or added to a complete block
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

theorem above_rectangle (hr : ranked H (A ∪ B) 2) (hf : Loopless H) (hd : Disjoint A B)
    (w : V → ℝ) :
    2*Fragments.price w (H \ rectangle A B) = links H w A A + links H w B B := by
  have hs : H \ rectangle A B ⊆ H := sdiff_subset
  have hz : links (H \ rectangle A B) w A B = 0 := by
    apply links_vanish
    intro i hi j hj h
    exact (mem_sdiff.mp h).2 (complete_mem hi hj)
  have he : links (H \ rectangle A B) w (A ∪ B) (A ∪ B) =
      2*Fragments.price w (H \ rectangle A B) := cross_total (rank_sub hr hs) (free_sub hf hs) w
  rw [←he,links_union hd,hz,links_keep w H (rectangle_left hd),links_keep w H (rectangle_right hd)]
  ring

theorem below_rectangle (H : Graph V) (w : V → ℝ) (hd : Disjoint A B) :
    Fragments.price w (rectangle A B \ H) = holes H w A B := by
  have hs : rectangle A B \ H ⊆ rectangle A B := sdiff_subset
  have ha : links (rectangle A B \ H) w A A = 0 :=
    links_vanish w fun i hi j hj h => rectangle_left hd i hi j hj (hs h)
  have hb : links (rectangle A B \ H) w B B = 0 :=
    links_vanish w fun i hi j hj h => rectangle_right hd i hi j hj (hs h)
  have hh : links (rectangle A B \ H) w A B = holes H w A B :=
    links_complement w H fun _ hi _ hj => complete_mem hi hj
  have he : links (rectangle A B \ H) w (A ∪ B) (A ∪ B) =
      2*Fragments.price w (rectangle A B \ H) :=
    cross_total (rank_sub (rectangle_rank hd) hs) (free_sub (rectangle_free hd) hs) w
  rw [links_union hd,ha,hb,hh] at he
  linarith only [he]

theorem offer_eq (hr : ranked H (A ∪ B) 2) (hf : Loopless H) (hd : Disjoint A B)
    (w : V → ℝ) :
    offer H w A B = skew (vol w A) (vol w B) +
      2*(Fragments.price w (H \ rectangle A B) + Fragments.price w (rectangle A B \ H)) := by
  rw [below_rectangle H w hd,mul_add,above_rectangle hr hf hd,offer,holes]
  ring

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
