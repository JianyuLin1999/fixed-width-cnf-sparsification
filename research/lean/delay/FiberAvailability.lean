import FiberTensor

/-!
# Removing the constant loss in the availability bound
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

theorem amplify {C : ℝ} (h : ∀ m : ℕ, 0 < m → m*x ≤ m*y + C) : x ≤ y := by
  by_contra! he
  have h₀ := sub_pos.mpr he
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 (C/(x-y)))
  have hp : 0 < m := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hm)
  have hh := (div_lt_iff₀ h₀).mp (lt_of_le_of_lt (le_max_right _ _) hm)
  linarith only [hh,h m hp]

theorem availability (hr : ranked H W r) (ht : Heavy q T H)
    (hq : 0 < q) (hh : Erasure.scale r*q ≤ p) (hu : p < 1) :
    (∑ i ∈ W, avail W p H i ^ 96) ≤ spare W p q T := by
  have hp := (mul_pos (Erasure.scale_pos r) hq).trans_le hh
  apply amplify (C:=2/clock p+1/4)
  intro m hm
  have he := raw (page_rank hr m) (page_price hr ht hq.le hm) hq hh hu
  rw [page_moment hr hp hu,scaled_spare,add_assoc] at he
  exact he

theorem static (hr : ranked H W r) (ht : Heavy q T H)
    (hq : 0 < q) (hh : Erasure.scale r*q ≤ p) (hu : p < 1) :
    (1-p)*T ≤ q * ∑ i ∈ W, (1 - avail W p H i ^ 96) := by
  have he := availability hr ht hq hh hu
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  unfold spare at he
  have hf := mul_le_mul_of_nonneg_right he hq.le
  rw [sub_mul,mul_assoc (1-p) (T/q),div_mul_cancel₀ _ hq.ne'] at hf
  linarith only [hf]

end
end Flagship.Containers.Routing.Fibers
