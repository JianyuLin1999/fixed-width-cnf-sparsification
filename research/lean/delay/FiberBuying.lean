import FiberPurchase

/-!
# Exact mean prices after independent singleton purchases
-/
namespace Flagship.Containers.Routing.Fibers
open Finset Function Fragments Real
open Vertex
open Erasure (IdealOn Inside)
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w M T u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

theorem tag_formula (A F : Finset V) (q δ : ℝ) :
    tagCost A q (δ*q) F = δ^(F \ A).card * q^F.card := by
  induction F using Finset.induction_on with
  | empty => simp [tagCost]
  | @insert i F hi ih =>
    rw [tagCost,prod_insert hi,←tagCost,ih,card_insert_of_notMem hi,pow_succ q]
    by_cases h : i ∈ A
    · have he : insert i F \ A = F \ A := by ext; simp; grind
      rw [he,split,if_pos h]
      ring
    have he : insert i F \ A = insert i (F \ A) := by ext; simp; grind
    rw [he,card_insert_of_notMem (fun h => hi (mem_sdiff.mp h).1),split,if_neg h,pow_succ]
    ring

theorem ticket_mean (hb : Based G (A ∪ B)) (q δ : ℝ) :
    Vertex.avg B (Vertex.ray δ) (fun X => ∑ F ∈ G, if F \ A ⊆ X then q^F.card else 0) =
      ∑ F ∈ G, tagCost A q (δ*q) F := by
  have he (g : Finset V → Finset V → ℝ) :
      Vertex.avg B (Vertex.ray δ) (fun X => ∑ F ∈ G, g X F) =
        ∑ F ∈ G, Vertex.avg B (Vertex.ray δ) (fun X => g X F) := by
    simp only [Vertex.avg,mul_sum]
    rw [sum_comm]
  rw [he]
  refine sum_congr rfl fun F hf => ?_
  have hs : F \ A ⊆ B := cut.mpr (hb F hf).2
  rw [Vertex.avg_pin hs _ (fun _ => q^F.card),Vertex.avg_const,tag_formula]
  simp [Vertex.ray]

theorem kept_mean (B : Finset V) (δ : ℝ) :
    Vertex.avg B (Vertex.ray δ) (fun X => ((B \ X).card : ℝ)) = (1-δ)*B.card := by
  have he : Vertex.avg B (Vertex.ray δ) (fun X => (X.card : ℝ)) = δ*B.card := by
    induction B using Finset.induction_on with
    | empty => simp
    | @insert i B hi ih =>
      have hh : Vertex.avg B (Vertex.ray δ) (fun X => ((insert i X).card : ℝ)) = δ*B.card+1 := by
        rw [←ih,←Vertex.avg_const B (Vertex.ray δ) 1,←Vertex.avg_plus]
        refine Vertex.avg_congr (fun X hx => ?_) _
        rw [card_insert_of_notMem (fun h => hi (hx h)),Nat.cast_add,Nat.cast_one]
      rw [Vertex.avg_insert hi,hh,ih,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,ray_apply]
      ring
  calc
    _ = Vertex.avg B (Vertex.ray δ) (fun X => (B.card:ℝ)-X.card) := by
      refine Vertex.avg_congr (fun X hx => ?_) _
      rw [card_sdiff_of_subset hx,Nat.cast_sub (card_le_card hx)]
    _ = _ := by rw [Vertex.avg_minus,Vertex.avg_const,he]; ring

end
end Flagship.Containers.Routing.Fibers
