import OrderBill
import HitResidual

/-!
# Simultaneous tracking by the first clique of each still uncovered vertex
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

namespace Hit

open OrderLaw
variable {R Q : Finset (Host n)}

def bill (Δ : ℕ) (F : Host n) (R : Finset (Host n)) :=
  (unhit Δ F).biUnion (fun v => complete (first Δ (early F R) v))

theorem bill_card (hf : F ⊆ pairs n) (hr : Run (pairs n) R) (Δ : ℕ) :
    ((bill Δ F R).card:ℝ) ≤ ((Δ+1).choose 2:ℝ) * isolatedCount Δ F := by
  have ht : (bill Δ F R).card ≤ (unhit Δ F).card * (Δ+1).choose 2 := by
    refine card_biUnion_le_card_mul _ _ _ fun v _ => ?_
    rw [complete,card_powersetCard]
    exact Nat.choose_le_choose _ (first_spec (hr.first_block hf) v Δ).2.1
  rw [mul_comm]
  exact_mod_cast ht

def mismatch (Δ : ℕ) (B A : Host n) (R : Finset (Host n)) :=
  ∃ G ∈ R, ∃ v ∈ unhit Δ (B ∪ G), v ∉ unhit Δ (B ∪ A ∪ G)

theorem charged (hb : B ⊆ pairs n) (ha : A ⊆ pairs n) (hr : Run (pairs n) R)
    (hg : G ∈ R) (hv : v ∈ unhit Δ (B ∪ G)) (hx : v ∉ unhit Δ (B ∪ A ∪ G))
    (hy : v ∈ unhit Δ (B ∪ A)) :
    1 ≤ OrderLaw.charge (pairs n) (bill Δ) B A R := by
  have he : B ∪ A ∪ G ∈ early (B ∪ A) R := (early_split _).mpr (Or.inr ⟨G,hg,rfl⟩)
  have hs := first_spec (hr.first_block (union_subset hb ha)) v Δ
  have ht := hs.2.2 _ he hx
  obtain ⟨hh,hc⟩ := mem_filter.mp ht
  have hm : ¬complete (first Δ (early (B ∪ A) R) v) ⊆ B ∪ G :=
    fun h => unhit_iff.mp hv ⟨_,mem_filter.mpr ⟨hh,h⟩,hs.1⟩
  obtain ⟨E,hE,hnot⟩ := not_subset.mp hm
  have hA : E ∈ A := by
    simp only [mem_union,not_or] at hnot
    exact ((mem_union.mp (hc hE)).resolve_right hnot.2 |> mem_union.mp).resolve_left hnot.1
  have hT : E ∈ bill Δ (B ∪ A) R := mem_biUnion.mpr ⟨v,hy,hE⟩
  unfold OrderLaw.charge
  refine le_trans ?_ (single_le_sum (f:=fun e => mark (e ∈ A) * mark (e ∈ bill Δ (B ∪ A) R))
    (fun _ _ => mul_nonneg (mark_nonneg _) (mark_nonneg _)) (ha hA))
  rw [mark_true hA,mark_true hT,one_mul]

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
