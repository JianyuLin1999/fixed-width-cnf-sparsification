import KeepGraph

/-!
# A weighted incidence inequality on one face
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

theorem two_weights {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a * b = c^2) :
    2 * c ≤ a+b := by
  by_contra! hl
  have h := mul_pos (sub_pos.mpr hl) (show 0 < 2*c+(a+b) by linarith)
  nlinarith only [h,sq_nonneg (a-b),he]

theorem delete_two (hq : ∀ v, 0 ≤ q v) (hu : u ∈ R) (hv : v ∈ R) :
    2 * product q R ≤ product q (R.erase u) * q v + product q (R.erase v) * q u := by
  apply two_weights (mul_nonneg (Rounding.product_nn hq _) (hq _))
    (mul_nonneg (Rounding.product_nn hq _) (hq _))
  rw [mul_mul_mul_comm, mul_comm (q v),←mul_mul_mul_comm,product,product,product,
    prod_erase_mul _ _ hu,prod_erase_mul _ _ hv,pow_two]

theorem all_deletions (hq : ∀ v, 0 ≤ q v) (R : Finset V) :
    (R.card:ℝ)^2 * product q R ≤ ∑ u ∈ R, product q (R.erase u) * charge q R := by
  have hh := sum_le_sum (s:=R) fun u hu =>
    sum_le_sum (s:=R) fun v hv => delete_two hq hu hv
  simp only [sum_add_distrib] at hh
  conv at hh =>
    rhs
    rhs
    rw [sum_comm]
  simp only [sum_const,nsmul_eq_mul,←mul_sum] at hh
  unfold charge
  linarith only [hh]

def flow (q : V → ℝ) (a : ℝ) (S : Finset V) (v : V) :=
  product q S * (a * q v + charge q S)

theorem enters (hq : ∀ v, 0 ≤ q v) (hc : R.card = j+1) (n : ℕ) :
    n * ((j:ℝ)+1) * product q R ≤ ∑ v ∈ R, flow q (n-j:ℝ) (R.erase v) v := by
  have he (v : V) (hv : v ∈ R) : flow q (n-j:ℝ) (R.erase v) v =
      ((n:ℝ)-j-1) * product q R + product q (R.erase v) * charge q R := by
    have hh : product q (R.erase v) * q v = product q R := prod_erase_mul R q hv
    rw [flow,charge,charge,sum_erase_eq_sub hv,←hh]
    ring
  rw [sum_congr rfl he,sum_add_distrib,sum_const,nsmul_eq_mul,hc,Nat.cast_add,Nat.cast_one]
  have ht := all_deletions hq R
  rw [hc,Nat.cast_add,Nat.cast_one] at ht
  linarith only [ht]

end
end Flagship.Containers.Routing.Persistence
