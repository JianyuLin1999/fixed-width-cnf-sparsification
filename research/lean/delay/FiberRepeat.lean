import FiberTariff
import FiberChance

/-!
# Cover prices and section masses on disjoint powers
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

theorem page_rank (hr : ranked H W r) (m : ℕ) :
    ranked (pile W m H) (page W m) r := by
  have hr' : ranked H (W ∪ ∅) r := by simpa
  simpa [book] using pile_rank hr' m

theorem page_price (hr : ranked H W r) (ht : Heavy q T H)
    (hq : 0 ≤ q) (hm : 0 < m) :
    Heavy q (m*T) (pile W m H) := by
  have hl : Vertex.Lower (tagCost W q q) T H := by
    intro G hg
    have hh := ht G hg
    simpa [tagCost,split,bill_sum] using hh
  have hv : (m:ℝ)*((m:ℝ)⁻¹) = 1 := mul_inv_cancel₀ (by positivity)
  intro G hg
  apply (pile_lower hv (Nat.cast_nonneg m) hq hq hl G hg).trans
  rw [bill_sum]
  apply le_of_eq
  refine sum_congr rfl fun D hd => ?_
  obtain ⟨hn,hs⟩ := on_cover (page_rank hr m).base hg D hd
  obtain ⟨z,hz⟩ := hn
  have hf : ¬ shared W D := fun h => h z hz (mem_product.mp (hs hz)).1
  simp [tariff,share,hf,rate,split,←mul_assoc,hv]

theorem page_join {D : Finset (V × ℕ)} (hs : D ⊆ page W m) (hx : X ⊆ W)
    (H : Graph V) (p : ℝ) :
    chance (page W (m+1)) p (pile W (m+1) H) (X.image (band m) ∪ D) =
      chance W p H X * chance (page W m) p (pile W m H) D := by
  rw [page_succ,chance,join_avg (band_page W m)]
  rw [embed_avg (band m) _ (Vertex.ray p) (fun _ _ => rfl),chance,←Vertex.avg_mul]
  refine Vertex.avg_congr (fun Y hy => ?_) _
  rw [chance,←Vertex.avg_scale]
  refine Vertex.avg_congr (fun Z hz => ?_) _
  have he := pile_succ (disjoint_empty_left (s:=W)) (union_subset hy hx)
    (empty_subset _) (union_subset hz hs) H
  simp only [image_empty,empty_union,union_empty,image_union] at he
  rw [union_union_union_comm]
  simp only [okay,he]
  split_ifs <;> grind

theorem page_zero (W : Finset V) (H : Graph V) (p : ℝ) (m : ℕ) :
    chance (page W m) p (pile W m H) ∅ = chance W p H ∅ ^ m := by
  induction m with
  | zero => simp [page,pile,chance,okay,Legal]
  | succ m ih =>
    simpa [ih,pow_succ'] using page_join (empty_subset (page W m)) (empty_subset W) H p

end
end Flagship.Containers.Routing.Fibers
