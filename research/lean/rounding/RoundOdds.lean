import RoundProductMean

/-!
# Sampling with odds equal to price divided by width
-/
namespace Flagship.Containers.Routing.Rounding
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {q p : V → ℝ} {b : Finset V → ℝ} {f : V → V}

def draw (q : V → ℝ) (k : ℕ) (v : V) : ℝ := q v / (k + q v)

omit [DecidableEq V] in
theorem draw_valid (hk : 0 < k) (hq : ∀ v, 0 ≤ q v) : Valid (draw q k) := by
  intro v
  have := hq v
  unfold draw
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (by positivity))⟩

omit [DecidableEq V] in
theorem odds_eq (hk : 0 < k) (hq : ∀ v, 0 ≤ q v) (v : V) :
    q v * (1 - draw q k v) = k * draw q k v := by
  have := hq v
  unfold draw
  field_simp
  ring

omit [DecidableEq V] in
theorem less (hk : 0 < k) (hq : ∀ v, 0 ≤ q v) (v : V) :
    draw q k v ≤ q v := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  exact div_le_self (hq v) (le_add_of_le_of_nonneg h (hq v))

omit [DecidableEq V] in
theorem product_bound (hk : 0 < k) (hq : ∀ v, 0 ≤ q v) (S : Finset V) :
    product (draw q k) S ≤ product q S :=
  prod_le_prod (fun v _ => (draw_valid hk hq v).1) (fun v _ => less hk hq v)

omit [DecidableEq V] in
theorem one_coordinate (hk : 0 < k) (hq : ∀ v, 0 ≤ q v) (v : V) :
    draw q k v + (1 - draw q k v) * q v ≤ (1 + 1/(k:ℝ))*q v := by
  rw [add_mul,one_mul,mul_comm (1 - draw q k v) (q v),odds_eq hk hq]
  have h : k * draw q k v ≤ q v := by
    rw [←odds_eq hk hq]
    exact mul_le_of_le_one_right (hq v) (by linarith [(draw_valid hk hq v).1])
  have h' : draw q k v ≤ (1/(k:ℝ))*q v := by
    rw [one_div,le_inv_mul_iff₀ (by positivity)]
    exact h
  linarith

end
end Flagship.Containers.Routing.Rounding
