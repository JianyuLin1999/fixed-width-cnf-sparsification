import KeepDiscount

/-!
# The sharp lower factor is attained by a pair of edges
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

theorem blocked_count (H : Graph V) (W : Finset V) (hy : Legal H Y) :
    (blocked H W Y).card ≤ H.card := by
  have he : (blocked H W Y).image (fun u => ({u} : Finset V)) ⊆ H.image (· \ Y) := by
    intro U hu
    obtain ⟨u,hv,rfl⟩ := mem_image.mp hu
    have hh := (mem_filter.mp hv).2
    unfold Legal at hh
    push Not at hh
    obtain ⟨E,hm,hs⟩ := hh
    obtain ⟨v,he,hv'⟩ := not_subset.mp (hy E hm)
    have h := (mem_insert.mp (hs he)).resolve_right hv'
    subst v
    refine mem_image.mpr ⟨E,hm,Subset.antisymm ?_
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨he,hv'⟩))⟩
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact mem_singleton.mpr ((mem_insert.mp (hs hi)).resolve_right hn)
  have hi : Injective (fun u => ({u} : Finset V)) := fun _ _ h => by simpa using h
  exact (card_image_of_injective _ hi).ge.trans ((card_le_card he).trans card_image_le)

theorem small_family (hc : H.card ≤ 2) (W : Finset V) (z q w : V → ℝ) :
    fanSum H W z q w = layer H W z q w 2 := by
  unfold fanSum layer transform volume
  refine sum_congr rfl fun Y _ => congrArg (product z Y * ·) (sum_congr rfl fun R _ => ?_)
  split
  next h =>
    dsimp only
    rw [if_pos (le_antisymm ((card_le_card h.2.1).trans
      ((blocked_count _ _ h.1).trans hc)) h.2.2)]
  rfl

theorem exact_lower (hb : Based H W) (hc : H.card ≤ 2) (hl : linear H)
    (hr : ∀ E ∈ H, E.card = k+1) (hd : 0 < d) (z w : V → ℝ) :
    gap H W z (fun _ => d) w = discount d k ^ 2 * cubic H W z (fun _ => d) w := by
  rw [linear_uniform hb hl hr,small_family hc,leading,layer_scale,layer_scale,discount]
  field_simp

end
end Flagship.Containers.Routing.Persistence
