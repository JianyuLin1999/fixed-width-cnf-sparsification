import SoftGroup
import HalfCost

/-!
# An integral cover adapted to an arbitrary configuration
-/
namespace Flagship.Containers.Routing.Soft
open Finset Function Fragments Shadow
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A B G : Graph V}
variable {W X Y Z E F S T P R : Finset V} {v : V} {f g : Finset V → ℝ}
variable {a b t x q u c y δ : ℝ} {k n m d : ℕ}

theorem pins_price (hq : 0 ≤ q) (U : Finset V) (H : Graph V) :
    bill q (pins (U.filter fun v => ∃ E ∈ H, v ∈ E)) ≤ q*U.card := by
  rw [bill_sum,pins,sum_image (show Set.InjOn (fun v : V => ({v} : Finset V))
      ↑(U.filter fun v => ∃ E ∈ H, v ∈ E) from
    fun _ _ _ _ he => singleton_inj.mp he)]
  simp only [card_singleton,pow_one,sum_const,nsmul_eq_mul]
  rw [mul_comm q]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset ..))) hq

theorem buy (hb : Based H W) (hl : Light H x) (hx : 0 < x) (hq : 0 < q) (X : Finset V) :
    let U := hot (energy H x) W X
    let L := H.filter (OpenAt (energy H x) X)
    Half.τ q H ≤ q * U.card + bill q (L.biUnion (group H X)) := by
  intro U L
  let J := pins (U.filter fun v => ∃ E ∈ H, v ∈ E)
  let K := L.biUnion (group H X)
  have h : Covers (J ∪ K) H := by
    constructor
    · intro E he
      by_cases hd : Disjoint E U
      · obtain ⟨S,hs,ho,hh⟩ := dispatch hb hl hx.le he hd
        exact ⟨E,mem_union_right _ (mem_biUnion.mpr
          ⟨S,mem_filter.mpr ⟨hs,ho⟩,mem_filter.mpr ⟨he,hh⟩⟩),Subset.rfl⟩
      · obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp hd
        exact ⟨{v},mem_union_left _ (mem_image.mpr
          ⟨v,mem_filter.mpr ⟨hv',E,he,hv⟩,rfl⟩),singleton_subset_iff.mpr hv⟩
    · intro F hf
      rcases mem_union.mp hf with h|h
      · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
        obtain ⟨E,he,h'⟩ := (mem_filter.mp hv).2
        exact ⟨singleton_nonempty _,E,he,singleton_subset_iff.mpr h'⟩
      · obtain ⟨S,_,h'⟩ := mem_biUnion.mp h
        have he : F ∈ H := (mem_filter.mp h').1
        exact ⟨(hb _ he).1,F,he,Subset.rfl⟩
  exact (Half.lower hb q _ h).trans ((subadd (fun _ => hq.le) J K).trans
    (add_le_add (pins_price hq.le U H) le_rfl))

end
end Flagship.Containers.Routing.Soft
