import PinTicket

/-!
# Total cost and support of the prescribed tickets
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

variable {ν : Fin m → Fin r} {ι : Fin r → Fin m} {π : Fin n → Fin r} {o : Fin m} {u₀ : Fin r} {I I' : Finset (Ticket n r)}

def queue (o : Fin m) (Z W : Finset (Fin n)) (e : Fin n → Fin m)
    (ν : Fin m → Fin r) (J : Host m) (Γ : Finset (Host n)) :=
  (Γ.filter fun C => loose C Z ⊆ W).biUnion (order o Z e ν J)

theorem queue_cost (o : Fin m) (Z W : Finset (Fin n)) (e : Fin n → Fin m) (ν : Fin m → Fin r)
    (hj : J ⊆ pairs m) (hd : Deg J Δ) (hg : Valid Γ) (P : Ticket n r → Prop) :
    bill P (queue o Z W e ν J Γ) ≤ tally m r Δ Z Γ := by
  refine (bill_over ..).trans ((sum_le_sum ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => charge_nn ..)))
  intro C hc
  obtain ⟨hn,hc'⟩ := hg _ (mem_filter.mp hc).1
  exact order_cost o ν e Z hj hd hn hc' P

theorem queue_support (ha : Patch J G₀ X Z e a) (hl : admissibleCover G₀ Λ)
    (hg : Γ ⊆ touched J Z e Λ) {i : Ticket n r} (hi : i ∈ queue o Z W e ν J Γ) :
    i.1.Nonempty ∧ i.1 ⊆ W := by
  obtain ⟨C,hC,hi⟩ := mem_biUnion.mp hi
  obtain ⟨f,_,rfl⟩ := mem_image.mp hi
  obtain ⟨hc,hw⟩ := mem_filter.mp hC
  obtain ⟨hc,_,g,hg⟩ := mem_filter.mp (hg hc)
  obtain ⟨hn,_,hd⟩ := hl _ hc
  obtain ⟨E,hE⟩ := hn
  obtain ⟨v,hv,hz⟩ := not_subset.mp (ha.out hd hg _ hE)
  exact ⟨⟨v,mem_sdiff.mpr ⟨supported hE hv,hz⟩⟩,hw⟩

theorem obstruct (h : Frame Z e ν ι) (hc : C ∈ Γ) (hw : loose C Z ⊆ W)
    (hk : ∀ i ∈ queue o Z W e ν J Γ, ¬fixedAt i.1 i.2 π) :
    ¬Match C J Z e (complete Z e ι π) := by
  intro hf
  obtain ⟨i,hi,ht⟩ := order_present h o hf
  exact hk _ (mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hc,hw⟩,hi⟩) ht

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
