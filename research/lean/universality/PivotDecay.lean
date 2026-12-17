import PivotBoost

/-!
# A fixed power saving for every proper overlap
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}


def decay (d : ℕ) : ℝ := 1/(2*(d:ℝ))

theorem decay_pos (hd : 0 < d) : 0 < decay d := by unfold decay;positivity

theorem overlap_exponent (hi : 2 ≤ i) (hd : i < d) (ha : 0 ≤ a)
    (hx : a * d.choose 2 ≤ decay d) :
    ((d-i:ℕ):ℝ) + (-exponent d + a) * ((d.choose 2 - i.choose 2:ℕ):ℝ) ≤ -decay d := by
  have hh : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have h₁ : (2:ℝ) ≤ i := by exact_mod_cast hi
  have h₂ : (i:ℝ) + 1 ≤ d := by exact_mod_cast hd
  rw [Nat.cast_sub hd.le,Nat.cast_sub (Nat.choose_le_choose _ hd.le)]
  have h : (d:ℝ) - i - exponent d * ((d.choose 2:ℝ)-i.choose 2) ≤ -2*decay d := by
    rw [Nat.cast_choose_two,Nat.cast_choose_two,exponent,decay]
    field_simp
    nlinarith
  linarith [mul_nonneg ha (Nat.cast_nonneg (α:=ℝ) (i.choose 2))]

theorem overlap_eventually (hΔ : 2 ≤ Δ) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, 0 ≤ p → p ≤ critical n Δ →
      overlapsBounded n (Δ+1) p (rate n (decay (Δ+1))) := by
  let d := Δ+1
  let a := decay d / (d.choose 2:ℝ)
  have hd : 3 ≤ d := by unfold d;omega
  have h₁ := decay_pos (show 0 < d by omega)
  have h₂ : 0 < d.choose 2 := Nat.choose_pos (by omega)
  have ha : 0 < a := by unfold a;positivity
  have ht : a * d.choose 2 ≤ decay d := (div_mul_cancel₀ _ (by positivity : (d.choose 2:ℝ) ≠ 0)).le
  filter_upwards [root_upper hΔ ha (by norm_num : (0:ℝ) ≤ 1),eventually_gt_atTop (0:ℕ)]
    with n hh hn
  rw [one_mul] at hh
  intro p hp hp' i hi hi'
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp (hp'.trans hh) _)
    (by positivity)).trans ?_
  rw [←Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ n),←Real.rpow_natCast,
    ←Real.rpow_add (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
    (overlap_exponent hi hi' ha.le ht)

end
end Flagship.Containers.Routing.Universality.Pivot
