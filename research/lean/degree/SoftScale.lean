import SoftQuotes
import HeadTransfer

/-!
# Compensating the cost of forcing a long edge
-/
namespace Flagship.Containers.Routing.Soft
open Finset Function Fragments Shadow
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A B G : Graph V}
variable {W X Y Z E F S T P R : Finset V} {v : V} {f g : Finset V → ℝ}
variable {a b t x q u c y δ : ℝ} {k n m d : ℕ}

theorem power_bound (hx : 0 < x) (hq : 0 < q) (ht : 0 < t)
    (hr : 256*q ≤ t*x^2) (hn : 4 ≤ n) :
    144 * (48*q/(t*x^2))^n ≤ 1/4 := by
  have hb : 48*q/(t*x^2) ≤ 3/16 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h := (pow_le_pow_left₀ (by positivity) hb n).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn)
  linarith

theorem cancel (hx : 0 < x) (hq : 0 < q) (ht : 0 < t) (n : ℕ) :
    q * (q/x)^n * (3 * 3^(n+1)) =
      144 * (48*q/(t*x^2))^n * (q/t) * (x^n/2^(n+1)) * (t/8)^(n+1) := by
  rw [pow_succ,pow_succ (2:ℝ),pow_succ (t/8)]
  simp only [div_pow,show (48:ℝ) = 2*3*8 by norm_num,mul_pow,←pow_mul]
  field_simp
  ring

omit [DecidableEq V] in
theorem scale (hx : 0 < x) (hq : 0 < q) (ht : 0 < t)
    (hr : 256*q ≤ t*x^2) (ha : t/4 ≤ a) (hu : a ≤ 1) (hs : 5 ≤ S.card) :
    charge q x S * (3 * 3^S.card) ≤ q/(4*t) * toll x S * (chance a)^S.card := by
  have hh : t/8 ≤ chance a := by
    have hw := chance_half (show 0 ≤ a by linarith) hu
    linarith
  have hj : charge q x S * (3 * 3^S.card) =
      144 * (48*q/(t*x^2))^(S.card-1) * (q/t) * toll x S * (t/8)^S.card := by
    simpa only [charge,toll,Nat.sub_add_cancel (show 1 ≤ S.card by omega)]
      using cancel hx hq ht (S.card-1)
  rw [hj]
  have hb : 144 * (48*q/(t*x^2))^(S.card-1) * (q/t) ≤ q/(4*t) := by
    exact (mul_le_mul_of_nonneg_right
      (power_bound hx hq ht hr (show 4 ≤ S.card-1 by omega)) (by positivity : 0 ≤ q/t)).trans_eq
      (by ring)
  exact mul_le_mul (mul_le_mul_of_nonneg_right hb (toll_nn hx.le S))
    (pow_le_pow_left₀ (by positivity) hh _) (by positivity)
    (mul_nonneg (by positivity) (toll_nn hx.le _))

end
end Flagship.Containers.Routing.Soft
