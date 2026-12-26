import RateDesignAverage

/-!
# The two increasing rectangles miss only the diagonal classes
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
namespace Design

variable {n m : ℕ} {W : ℝ}

def diagonal (W : ℝ) (A B : Finset (Site n m)) :=
  ∑ i, load W A i * load W B i / m

theorem predicted_sum (W : ℝ) (A B : Finset (Site n m)) :
    predicted W A B + predicted W B A + diagonal W A B =
      vol (mass n m W) A * vol (mass n m W) B / m := by
  have he : diagonal W A B = ∑ i : Fin n, ∑ j : Fin n,
      if i = j then load W A i * load W B j / m else 0 := by simp [diagonal]
  rw [predicted,predicted,he,←sum_load,←sum_load,sum_mul]
  simp only [Finset.mul_sum]
  rw [sum_comm (f := fun i j => load W B i * (later W A i j * (1 / m))),
    ←sum_add_distrib,←sum_add_distrib]
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_div,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|rfl|h
  · simp [later,h,not_lt_of_ge h.le,h.ne]; ring
  · simp [later]
  · simp [later,h,not_lt_of_ge h.le,h.ne']; ring

theorem diagonal_le (hn : 0 < n) (hm : 0 < m) (hw : 0 ≤ W) (A B : Finset (Site n m)) :
    |diagonal W A B| ≤ W^2 / √n := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs : √(n:ℝ) ≤ n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [hn']
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin n, (W/n) * (W/n) := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_div,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ m)]
      exact (div_le_self (by positivity) hm').trans
        (mul_le_mul (load_bound hm hw A i) (load_bound hm hw B i) (abs_nonneg _) (by positivity))
    _ = W^2 / n := by
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
      field_simp
    _ ≤ W^2 / √n := div_le_div_of_nonneg_left (sq_nonneg W) (by positivity) hs

end Design
end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
