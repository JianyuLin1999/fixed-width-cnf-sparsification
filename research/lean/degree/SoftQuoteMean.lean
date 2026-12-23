import SoftScale

/-!
# The price of completing one edge under the tilted measure
-/
namespace Flagship.Containers.Routing.Soft
open Finset Function Fragments Shadow
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A B G : Graph V}
variable {W X Y Z E F S T P R : Finset V} {v : V} {f g : Finset V → ℝ}
variable {a b t x q u c y δ : ℝ} {k n m d : ℕ}

theorem quote_mean (hs : S ⊆ W) (hn : 5 ≤ S.card) (hx : 0 < x)
    (hq : 0 < q) (ht : 0 < t) (hr : 256*q ≤ t*x^2) (ha : t/4 ≤ a)
    (hu : a ≤ 1) (f : Finset V → ℝ) :
    law W a (quote q x f S) ≤
      q/(4*t) * toll x S * law W a (fun X => wt f X * bit (S ⊆ X)) := by
  rw [pin hs,←mul_assoc,←law_scale]
  have hp : 0 < a := lt_of_lt_of_le (by positivity) ha
  refine law_mono hp.le fun X _ => ?_
  rw [quote,bit]
  by_cases ho : OpenAt f X S
  · rw [if_pos ho,mul_one]
    refine le_trans (mul_le_mul_of_nonneg_left (open_weight ho)
      (show 0 ≤ charge q x S by unfold charge;positivity)) ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (scale hx hq ht hr ha hu hn) (Real.exp_pos _).le
  · rw [if_neg ho,mul_zero,zero_mul]
    have hh := chance_pos hp
    unfold toll wt
    positivity

theorem total_mean (hb : Based H W) (hn : ∀ S ∈ H, 5 ≤ S.card) (hx : 0 < x)
    (hq : 0 < q) (ht : 0 < t) (hr : 256*q ≤ t*x^2)
    (ha : t/4 ≤ a) (hu : a ≤ 1) :
    let f := energy H x
    law W a (fun X => ∑ S ∈ H, quote q x f S X) ≤
      q/(4*t) * law W a (fun X => f X * wt f X) := by
  intro f
  rw [law_sum H (quote q x f)]
  refine (sum_le_sum fun S hS =>
    quote_mean (hb S hS).2 (hn S hS) hx hq ht hr ha hu f).trans_eq ?_
  simp only [mul_assoc,←law_scale]
  rw [←law_sum H (fun S X => q/(4*t) * (toll x S * (wt f X * bit (S ⊆ X))))]
  refine law_congr ?_ a
  intro X _
  dsimp only [f]
  conv_rhs => arg 2; arg 1; unfold energy
  rw [sum_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end
end Flagship.Containers.Routing.Soft
