import BlockPay
import BlockQuery

/-!
# One step of the row calculation
-/
namespace Flagship.Containers.Routing.Transversal
open Finset Function Fragments
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b f g : Finset V → ℝ}

theorem update (hv : v ∉ S) (p q : V → ℝ) :
    slack p q (insert v S) = slack p q S + rests p S * p v - q v := by
  unfold slack rests
  rw [sum_insert hv,prod_insert hv]
  ring

theorem balance (hp : Valid p) (hv : v ∈ W) (hs : v ∉ S)
    (hl : 0 ≤ slack p q S) (hx : claim A q b v ≤ x)
    (h₁ : claim A q b v ≤ mean (W.erase v) p (addBack v f))
    (h₀ : mass (remaining A v) q b ≤ rests p (insert v S) * mean (W.erase v) p f +
      slack p q (insert v S) * claim A q b v) :
    mass A q b ≤ rests p S * mean W p f + slack p q S * x := by
  have ht : rests p (insert v S) = (1 - p v) * rests p S := prod_insert hs
  rw [update hs,ht] at h₀
  rw [separate A q b v,expose_erase hv]
  unfold addBack at h₁
  linarith only [h₀,mul_le_mul_of_nonneg_left hx hl,
    mul_le_mul_of_nonneg_left h₁ (mul_nonneg (rests_nn hp S) (hp v).1)]

end
end Flagship.Containers.Routing.Transversal
