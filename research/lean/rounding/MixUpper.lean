import MixParts
import MixTilt

/-!
# Costs and losses for one coordinate slice
-/
namespace Flagship.Containers.Routing.Rounding.Mixture
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W U X Y S F E : Finset V} {v₀ : V}
variable {a : I → ℝ} {p q : V → ℝ} {b c t s x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable [NeZero r]
variable {E X : Finset (Word r m)}

theorem around (x : Word r m) (j : Fin m) (k : ℕ) :
    ∃ E ∈ part r m k j, x ∈ E := by
  let f (i : Fin r) := rotate i x
  have hz : missing (univ.image f) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro u hu
    exact (mem_filter.mp hu).2 _ (mem_image_of_mem f (mem_univ (-x u))) (rotate_zero x u)
  have he : univ.image f ∈ family r m k :=
    mem_family.mpr ⟨univ_nonempty.image _,card_image_le.trans (by simp),by simp [hz]⟩
  refine ⟨_,mem_filter.mpr ⟨he,by simp [hz]⟩,mem_image.mpr ⟨0,mem_univ _,?_⟩⟩
  funext u
  change x u + 0 = x u
  exact add_zero (x u)

theorem pins_part (j : Fin m) (k : ℕ) :
    Covers (pins (slice r m j)) (part r m k j) := by
  constructor
  · intro E he
    obtain ⟨x,hx,h⟩ := part_hit j he
    exact ⟨{x},mem_image_of_mem _ h,singleton_subset_iff.mpr hx⟩
  intro S hs
  obtain ⟨x,_,rfl⟩ := mem_image.mp hs
  obtain ⟨E,he,hh⟩ := around x j k
  exact ⟨singleton_nonempty _,E,he,singleton_subset_iff.mpr hh⟩

theorem slice_real (j : Fin m) :
    ((slice r m j).card:ℝ) = (Fintype.card (Word r m):ℝ)/r := by
  rw [eq_div_iff (by exact_mod_cast NeZero.ne r : (r:ℝ) ≠ 0),mul_comm]
  exact_mod_cast slice_size j

theorem price_part (j : Fin m) (b : ℝ) :
    price (fun _ => b) (pins (slice r m j)) = b / r * Fintype.card (Word r m) := by
  unfold price pins
  rw [sum_image singleton_injective.injOn]
  simp only [prod_singleton,sum_const,nsmul_eq_mul,slice_real]
  ring

theorem loss_part (j : Fin m) (ht : 0 < t) :
    loss univ (fun _ => coin t) (part r m k j) ≤ t / r * Fintype.card (Word r m) := by
  have h := test_loss (W:=univ) (subset_univ (slice r m j)) ht (fun E (h : E ∈ part r m k j) =>
    part_hit _ h)
  rw [slice_real] at h
  exact h.trans (le_of_eq (by ring))

end
end Flagship.Containers.Routing.Rounding.Mixture
