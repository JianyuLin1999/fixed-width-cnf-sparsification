import TileRemainder

/-!
# Uniformly negligible auxiliary and boundary costs under saturation
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
open Real Color Flagship.Projected Flagship.Grouping
variable [Fintype J] [DecidableEq J] [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X]
variable (f : (Fin d × U) ↪ Fin n)


theorem wire_bill (R : Rule (Fin k) U)
    (hd : d * Fintype.card U ≤ n)
    (hb : (R.book.card:ℝ) ≤ Fintype.card U * exp (β*L))
    (hu : (Fintype.card U:ℝ) ≤ exp (δ*L)) (hr : 0 ≤ β) (hl : 0 ≤ L) :
    (wires n d R:ℝ) ≤ n * (2*exp ((β+δ)*L)) := by
  have hh : (d:ℝ)*Fintype.card U ≤ n := by exact_mod_cast hd
  have h₁ : (d:ℝ)*R.book.card ≤ n * exp (β*L) := by
    apply (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg d)).trans
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right hh (exp_pos _).le
  have h₂ : (n:ℝ) ≤ n*exp (β*L) :=
    le_mul_of_one_le_right (by positivity) (one_le_exp (mul_nonneg hr hl))
  unfold wires
  push_cast
  apply (mul_le_mul (add_le_add h₂ h₁) hu (by positivity) (by positivity)).trans
  rw [add_mul β,exp_add]
  exact le_of_eq (by ring)

theorem small_wires (hk : 1 ≤ k) (hη : 0 < η) (hs : β < 1) :
    ∀ᶠ L : ℝ in atTop, ∀ n b w : ℕ, 2*k ≤ n → exp L ≤ (n:ℝ)^(k-1) →
      (n:ℝ)*exp L ≤ b → (w:ℝ) ≤ n*(2*exp (β*L)) →
      w ≤ b ∧ (4*(w:ℝ))*(k*L) ≤ η/2*n.choose k := by
  let K := (2:ℝ)^k * k.factorial
  have hK : 0 < K := by unfold K; positivity
  filter_upwards [dominate 0 hs 2,dominate 1 hs (16*k*K/η),eventually_gt_atTop (0:ℝ)]
    with L h₀ h₁ hL
  intro n b w hn he hb hw
  simp only [pow_zero,pow_one,one_mul,mul_one] at h₀ h₁
  constructor
  · exact Nat.cast_le (α:=ℝ) |>.mp (hw.trans
      ((mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg _)).trans hb))
  have hv : (n:ℝ) * exp L ≤ K*n.choose k := by
    refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans ?_
    rw [←pow_succ',Nat.sub_add_cancel hk]
    exact volume_price hn
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hη] at h₁
  apply le_of_mul_le_mul_right _ hK
  have hz := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) n)
  linarith [mul_le_mul_of_nonneg_right hv hη.le,
    mul_le_mul_of_nonneg_right hw (show 0 ≤ (k:ℝ)*L*K by positivity)]

theorem few_spares (hk : 1 ≤ k) (hη : 0 < η) (hs : δ < 1/(k:ℝ)) :
    ∀ᶠ L : ℝ in atTop, ∀ n d u : ℕ, 1 ≤ n → n < d*u+u → exp L ≤ (n:ℝ)^(k-1) →
      (u:ℝ) ≤ exp (δ*L) →
      (1-(k:ℝ)*(η/(2*k*k*L)))*n.choose k ≤ (d.choose k:ℝ)*((u:ℝ)^k) ∧
      (k:ℝ)*(η/(2*k*k*L)) ≤ 1/2 := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  filter_upwards [dominate 1 hs (2*k*k*k/η),eventually_ge_atTop η] with L ht hl
  have hL := hη.trans_le hl
  intro n d u hn hd he hu
  have hx : η ≤ (k:ℝ)*L := hl.trans (le_mul_of_one_le_left hL.le hk')
  have hy : (k:ℝ)*(η/(2*k*k*L)) ≤ 1/2 := by
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) k)]
  refine ⟨floor_volume hd ?_ ?_,hy⟩
  · apply le_trans (le_mul_of_one_le_left (by positivity) hk')
    linarith
  rw [pow_one] at ht
  have hh := (mul_le_mul_of_nonneg_left hu
    (show 0 ≤ 2*(k:ℝ)*k*k/η*L by positivity)).trans (ht.trans (exp_floor hk hn he))
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hη] at hh
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith

end
end Typical.Boxes
