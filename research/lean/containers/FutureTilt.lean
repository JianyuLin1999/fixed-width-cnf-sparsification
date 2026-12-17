import FutureLaw

/-!
# A root tilt with dimension-free control of the next logarithmic loss
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

namespace Sprinkle
variable {f g₀ : Finset V → ℝ} {L K M : ℕ}

def tilt (H : Graph V) (W : Finset V) (t : ℝ) (m : ℕ) (X : Finset V) :=
  Z H W t X ^ (1 / (m:ℝ))

theorem tilt_nn (ht : 0 ≤ t) (H : Graph V) (W X : Finset V) (m : ℕ) :
    0 ≤ tilt H W t m X := Real.rpow_nonneg (Z_nonneg ht _ _ _) _

theorem tilt_anti (ht : 0 ≤ t) (H : Graph V) (W : Finset V) (m : ℕ) :
    Antitone (tilt H W t m) :=
  fun _ _ h => Real.rpow_le_rpow (Z_nonneg ht _ _ _) (Z_anti ht _ _ h) (by positivity)

theorem tilt_pow (ht : 0 ≤ t) (hm : 0 < m) (H : Graph V) (W X : Finset V) :
    tilt H W t m X ^ m = Z H W t X := by
  rw [tilt,←Real.rpow_mul_natCast (Z_nonneg ht _ _ _),one_div,
    inv_mul_cancel₀ (show (m:ℝ) ≠ 0 by positivity),Real.rpow_one]

theorem tilt_zero (hm : 0 < m) (hx : ¬ Legal H X) (W : Finset V) (t : ℝ) :
    tilt H W t m X = 0 := by
  rw [tilt,Z_zero hx,Real.zero_rpow (by positivity)]

omit [DecidableEq V] in
theorem law_nn (ha : 0 ≤ a) (hf : ∀ S, 0 ≤ f S) (W : Finset V) :
    0 ≤ law W a f := by
  conv_lhs => rw [←law_const W a 0]
  exact law_mono ha fun X _ => hf X

theorem tensor_root (ha : 0 ≤ a) (hf : ∀ S, 0 ≤ f S) (hg : Antitone f)
    (W : Finset V) (m : ℕ) :
    law W (m*a) (fun X => f X ^ m) ≤ (law W a f)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← law_union,pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (law_nn ha hf W))
    rw [mul_comm _ (law W a f),←law_scale]
    refine law_mono (by positivity) fun X _ => ?_
    rw [mul_comm (law W a f),←law_scale]
    exact law_mono ha fun Y _ => by
      rw [pow_succ]
      exact mul_le_mul (pow_le_pow_left₀ (hf _) (hg subset_union_left) _)
        (hg subset_union_right) (hf _) (pow_nonneg (hf _) _)

theorem tilt_compare (ha : 0 ≤ a) (ht : 0 ≤ t) (hm : 0 < m)
    (H : Graph V) (W : Finset V) :
    Z H W (m*a+t) ∅ ≤ (law W a (tilt H W t m))^m := by
  have h := tensor_root ha (fun X => tilt_nn ht H W X m) (tilt_anti ht H W m) W m
  simp_rw [tilt_pow ht hm] at h
  rw [start,←law_union]
  exact h

end Sprinkle

end
end Flagship.Containers.Routing
