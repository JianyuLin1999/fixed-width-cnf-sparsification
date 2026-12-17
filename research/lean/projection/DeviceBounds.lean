import DamageControl

/-!
# Both local moment inequalities for the exact positive block
-/
namespace Robust.Design
open Finset
open scoped Classical
noncomputable section
variable {r d w g l k : ℕ}

theorem part_count (hg : 1 ≤ g) (r : ℕ) :
    (partials r g).card ≤ r*2^r * g^(r-1) := by
  have hh := adjacent g r
  rw [← partials_card] at hh
  refine Nat.le_trans (by omega : (partials r g).card ≤ r*(g+1)^(r-1)) ?_
  rw [mul_assoc]
  refine Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left (by omega : g+1 ≤ 2*g) _) ?_)
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem room_of_large {U : ℕ} (hw : 5 ≤ w) (hr : 0 < r) (hu : 2 ≤ U)
    (hw' : w ≤ U) (he : 2^(2*w) ≤ U) (hr' : r ≤ U) (ht : 2^r ≤ U)
    (hg : U^6 ≤ g) : Room r g w := by
  have h₁ : 1 ≤ U := by omega
  have h₂ : 1 ≤ g := (one_le_pow₀ h₁).trans hg
  have h₃ := one_le_pow₀ (n:=r-1) h₂
  have h₄ : w ≤ U*U*g^(r-1) :=
    hw'.trans ((Nat.le_mul_of_pos_right _ h₁).trans (Nat.le_mul_of_pos_right _ h₃))
  have h₅ : (partials r g).card ≤ U*U*g^(r-1) :=
    (part_count h₂ r).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hr' ht))
  have h₆ : w*2^(2*w)*((partials r g).card+w) ≤ g^r := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul hw' he) (Nat.add_le_add h₅ h₄)).trans ?_
    conv => rhs; rw [← Nat.sub_add_cancel hr,pow_succ']
    have hh : 2*U^4 ≤ g := by
      refine le_trans (Nat.mul_le_mul_right _ hu) (le_trans ?_ hg)
      rw [← pow_succ']
      exact Nat.pow_le_pow_right h₁ (by decide)
    linarith only [Nat.mul_le_mul_right (g^(r-1)) hh]
  refine ⟨hw,h₂,?_⟩
  rw [digit_size]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_upper w)
    (by positivity)) (by positivity)) ?_
  exact_mod_cast h₆

namespace Shape
variable (h : Shape r d w k)
include h

theorem room : Room r (choices d k) w := by
  obtain ⟨a,_,c,e⟩ := h.big
  obtain ⟨u,v⟩ := h.dp
  have h₁ := h.width
  have h₂ := h.kp
  exact room_of_large (U:=fieldSize d) h.slots h.rpos (by omega) (by omega)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)) e
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    (Nat.pow_le_pow_right (field_pos _) (by omega))

theorem block : (device r d (choices d k) w (copies d k) k).Block w (6/(w:ℝ)) :=
  h.real.block h.room h.rpos h.fit

end Shape

end
end Robust.Design
