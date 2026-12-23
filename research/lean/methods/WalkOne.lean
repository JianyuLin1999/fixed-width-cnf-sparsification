import WalkUntouched

/-!
# Charging a single center and any number of empty rows
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


theorem hit_by (hr : ranked H W r) (hw : ∀ v, 0 ≤ w v) (C : Finset V)
    (h : ∀ E ∈ H, ∃ v ∈ E, v ∈ C) :
    value w H ≤ ∑ v ∈ C, w v := by
  let f := fun v : V => ({v} : Finset V)
  have he : price w (C.image f) = ∑ v ∈ C, w v := by
    rw [price,sum_image (show Set.InjOn f ↑C from fun _ _ _ _ he => singleton_inj.mp he)]
    simp [f]
  refine (pay hr.base hw (G:=C.image f) ?_).trans_eq he
  intro E he
  obtain ⟨v,hv,hh⟩ := h E he
  exact ⟨{v},mem_image_of_mem f hh,singleton_nonempty _,singleton_subset_iff.mpr hv⟩

namespace Gates
variable {w : Site n k → ℝ} {i : Fin n}

theorem fallback (hn : k < n) (hw : ∀ v, 0 ≤ w v) (hu : ∀ v, w v ≤ c) :
    value w (family n k) ≤ (k+1:ℝ) * c := by
  obtain ⟨T,-,ht⟩ := exists_subset_card_eq
    (s:=(univ : Finset (Fin n))) (n:=k+1) (by rw [card_univ,Fintype.card_fin];exact hn)
  have hh : ∀ E ∈ family n k, ∃ v ∈ E, v ∈ T.image (center k) := by
    intro E he
    obtain ⟨j,hj,hm⟩ := has_center (T:=T) (by omega) he
    exact ⟨_,hm,mem_image_of_mem _ hj⟩
  refine (hit_by (rank hn le_rfl) hw _ hh).trans
    ((sum_le_sum (fun v _ => hu v)).trans_eq ?_)
  have hi : Injective (center k (n:=n)) := fun _ _ h => congrArg Prod.fst h
  rw [sum_const,nsmul_eq_mul,card_image_of_injective _ hi,ht,Nat.cast_add,Nat.cast_one]

theorem exact_price (hk : 0 < k) (hn : k < n) :
    τ 1 (family n k) = (k:ℝ)+1 := by
  exact le_antisymm ((fallback hn (fun _ => zero_le_one) (fun _ => le_rfl)).trans_eq
    (mul_one _)) (lower_price hk hn)

theorem reduced (hn : k < n) (hw : ∀ v, 0 ≤ w v)
    (h : ∀ u : Fin k, ∃ v ∈ block i u, w v = 0) :
    value w (family n k) ≤ w (center k i) := by
  refine (buy (rank hn le_rfl) hw (center k i)).trans ?_
  rw [add_le_iff_nonpos_right]
  refine (hit_by (rank_cut (rank hn le_rfl) _) hw (univ.filter fun v => w v = 0) ?_).trans ?_
  · intro E he
    obtain ⟨he,hv⟩ := in_cut.mp he
    obtain ⟨S,f,-,rfl⟩ := member.mp he
    obtain ⟨v,hm,h₀⟩ := h (f i)
    have hi : i ∈ S := by by_contra h';exact hv (centers h' f)
    exact ⟨v,includes hi f hm,mem_filter.mpr ⟨mem_univ _,h₀⟩⟩
  exact (sum_eq_zero (f:=w) (s:=univ.filter fun v => w v = 0) (fun _ hv => (mem_filter.mp hv).2)).le

end Gates

end
end Flagship.Containers.Routing.Half.Walk
