import TileOverhead

/-!
# Uniform exponential tails and size inequalities for rounded macro group counts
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


theorem exponent (hk : 1 ≤ k) (hη : 0 < η) (ht : 0 < t) (hs : (k:ℝ)*δ < γ) :
    ∀ᶠ L : ℝ in atTop, ∀ n d u : ℕ,
      ((n.choose k:ℝ)/2 ≤ (d.choose k:ℝ)*((u:ℝ)^k)) →
      (u:ℝ) ≤ exp (δ*L) →
      (n.choose k:ℝ)/exp (γ*L) ≤ (d.choose k:ℝ)*(t*η/2)/(k*L) := by
  filter_upwards [dominate 1 hs (4*k/(t*η)),eventually_gt_atTop (0:ℝ)] with L hh hl
  intro n d u hn hu
  rw [pow_one,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hh
  have he := pow_le_pow_left₀ (Nat.cast_nonneg _) hu k
  rw [←exp_nat_mul,←mul_assoc] at he
  have hv := hn.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
  rw [div_le_div_iff₀ (exp_pos _) (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hv (show 0 ≤ (k:ℝ)*L by positivity),
    mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) (d.choose k))]

def FitsScale (k : ℕ) (η β δ γ t L : ℝ) :=
  ∀ n b d : ℕ, 1 ≤ n → exp L ≤ (n:ℝ)^(k-1) → (n:ℝ)*exp L ≤ b →
  ∀ (U : Type) [Fintype U] [DecidableEq U] (f : (Fin d × U) ↪ Fin n)
    (R : Rule (Fin k) U),
    d * Fintype.card U ≤ n → n < d * Fintype.card U + Fintype.card U →
    (Fintype.card U:ℝ) ≤ exp (δ*L) → (R.book.card:ℝ) ≤ Fintype.card U * exp (β*L) →
    wires n d R ≤ b ∧
    ((spareEdges f k).card + 4*(wires n d R:ℝ))*(k*L) ≤ η*n.choose k ∧
    (n.choose k:ℝ)/exp (γ*L) ≤ (d.choose k:ℝ)*(t*η/2)/(k*L)

theorem fitted (hk : 1 ≤ k) (hη : 0 < η) (ht : 0 < t) (hβ : 0 < β)
    (h₁ : β+δ < 1) (h₂ : δ < 1/(k:ℝ)) (h₃ : (k:ℝ)*δ < γ) :
    ∀ᶠ L : ℝ in atTop, FitsScale k η β δ γ t L := by
  have hv : Tendsto (fun L : ℝ => exp ((1/(k:ℝ))*L)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
  filter_upwards [few_spares hk hη h₂,small_wires hk hη h₁,exponent hk hη ht h₃,
    eventually_gt_atTop (0:ℝ),hv.eventually (eventually_ge_atTop ((2:ℝ)*k))] with L hh hS hE hl hK
  intro n b d hn he hb U _ _ f R hd ha hu hB
  have hn' : 2*k ≤ n := by exact_mod_cast hK.trans (exp_floor hk hn he)
  obtain ⟨hw,hc⟩ := hS n b _ hn' he hb (wire_bill R hd hB hu hβ.le hl.le)
  obtain ⟨hq,hp⟩ := hh _ _ _ hn ha he hu
  have hm := total_volume f k
  rw [slice,Fintype.card_fin] at hm
  have hsp : ((spareEdges f k).card:ℝ) ≤ ((k:ℝ)*(η/(2*k*k*L)))*n.choose k := by linarith
  have htail : (n.choose k:ℝ)/2 ≤ (d.choose k:ℝ)*((Fintype.card U:ℝ)^k) := by
    linarith [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α:=ℝ) (n.choose k))]
  refine ⟨hw,?_,hE n d _ htail hu⟩
  have heq : ((k:ℝ)*(η/(2*k*k*L)))*n.choose k*(k*L) = η/2*n.choose k := by field_simp
  linarith [mul_le_mul_of_nonneg_right hsp (show 0 ≤ (k:ℝ)*L by positivity)]

end
end Typical.Boxes
