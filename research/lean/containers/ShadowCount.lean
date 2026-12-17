import ShadowWeights

/-!
# Relative cost of extensions inside certificate-dependent downsets
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Shadow
variable {X Z : Finset V} {L : Finset V → Finset V → Prop}
variable {u z : Finset V × Finset V}

def scope (W : Finset V) := W.powerset ×ˢ W.powerset

def patch (A : Graph V) (L : Finset V → Finset V → Prop) (W : Finset V) :=
  (scope W).filter (fun u => (Among A L u).Nonempty)

def inPlace (A : Graph V) (L : Finset V → Finset V → Prop) (Y : Finset V) :=
  ∃ E ∈ A, E ⊆ Y ∧ L E Y

def home (A : Graph V) (L : Finset V → Finset V → Prop) (W : Finset V) :=
  (scope W).filter (fun u => inPlace A L u.1)

theorem pass_mem (hu : u ∈ patch A L W) : pass A L u ∈ home A L W := by
  obtain ⟨hs,h⟩ := mem_filter.mp hu
  obtain ⟨hY,hR⟩ := mem_product.mp hs
  replace hY := mem_powerset.mp hY
  replace hR := mem_powerset.mp hR
  rw [home,mem_filter,scope,mem_product,mem_powerset,mem_powerset]
  exact ⟨⟨union_subset hY ((take_mem h).2.1.trans (union_subset hY hR)),
    sdiff_subset.trans hR⟩, stationed h⟩

theorem shadow_sum (hd : Down L) (hr : ∀ E ∈ A, E.card ≤ k) (hp : 0 < p) (hq : 0 ≤ q)
    (W : Finset V) :
    ∑ u ∈ patch A L W, cost p q u ≤
      (1 + q/p)^k * ∑ z ∈ home A L W, cost p q z := by
  rw [← sum_fiberwise_of_maps_to
      (show ∀ u ∈ patch A L W, pass A L u ∈ home A L W from fun _ hu => pass_mem hu),
    mul_sum]
  refine sum_le_sum fun z hz => ?_
  have h0 : (Among A L z).Nonempty := by
    obtain ⟨E,he,hs,hl⟩ := (mem_filter.mp hz).2
    exact ⟨E,he,hs.trans subset_union_left, by rwa [union_eq_left.mpr hs]⟩
  apply (fiber_cost hd hp hq _ (fun _ hu =>
    (mem_filter.mp (mem_filter.mp hu).1).2) (fun _ hu => (mem_filter.mp hu).2)).trans
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp [div_nonneg hq hp.le])
    (hr _ (take_mem h0).1)) (by unfold cost; positivity)

end Shadow

end
end Flagship.Containers.Routing
