import PinLists

/-!
# Only the fringe pays for tests meeting the patch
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

namespace Pin
variable {Z X Y : Finset (Fin n)} {A₀ B₀ : Finset (Fin m)} {K L M c : ℕ} {Λ Γ : Finset (Host n)} {G₀ : Host n} {e : Fin n → Fin m}

theorem price_at (hq : 0 ≤ q) (hz : z ≤ q / 4) (hz' : 0 ≤ z)
    (hv : v ∈ Z) (hc : v ∈ vertices C) :
    z^C.card ≤ ∑ y ∈ Z, localRate q y C := by
  refine le_trans ?_ (single_le_sum (f := fun y => localRate q y C)
    (fun y _ => localRate_nn hq y C) hv)
  simpa only [localRate,if_pos hc,rateCost] using pow_le_pow_left₀ hz' hz C.card

theorem fringe_cost (hq : 0 ≤ q) (hz : z ≤ q / 4) (hz' : 0 ≤ z)
    (ht : ∀ C ∈ Γ, ∃ v ∈ Z, v ∈ vertices C) (hs : Γ ⊆ Λ)
    (hl : Disjoint Z (exceptional q Λ)) :
    Routing.bill z Γ ≤ Z.card := by
  unfold Routing.bill Fragments.price
  simp only [prod_const]
  have hh (C) (hc : C ∈ Γ) : z^C.card ≤ ∑ y ∈ Z, localRate q y C := by
    obtain ⟨v,hv,hc⟩ := ht _ hc
    exact price_at hq hz hz' hv hc
  apply (sum_le_sum hh).trans
  rw [sum_comm]
  have hx (v) (hv : v ∈ Z) : (∑ C ∈ Γ, localRate q v C) ≤ 1 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => localRate_nn hq v _)) ?_
    exact le_of_not_ge fun h => disjoint_left.mp hl hv (mem_filter.mpr ⟨mem_univ _,h⟩)
  simpa only [sum_const,nsmul_eq_mul,mul_one] using sum_le_sum hx

theorem touch_price (hn : 0 < n) (hu : rate n (η/2) ≤ 1/4)
    (ha : Patch J G₀ X Z e a) (hl : admissibleCover G₀ Λ)
    (hh : Disjoint (Z \ X) (exceptional (rate n (α+2*η)) Λ)) :
    Routing.bill (rate n (α+2*η+η/2)) (touched J Z e Λ) ≤ Z.card := by
  have hp := rate_pos hn (α+2*η)
  have hq : rate n (α+2*η+η/2) ≤ rate n (α+2*η)/4 := by
    rw [rate_add hn]
    exact (mul_le_mul_of_nonneg_left hu hp.le).trans_eq (by ring)
  exact (fringe_cost hp.le hq (rate_pos hn _).le (fun _ => touch_fringe ha hl)
    (filter_subset ..) hh).trans (Nat.cast_le.mpr (card_le_card sdiff_subset))

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
