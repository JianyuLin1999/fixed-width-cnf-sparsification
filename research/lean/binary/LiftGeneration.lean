import LiftExplicit

/-!
# Counting pair marks and direction-window tests for the explicit obstruction
-/
namespace Flagship.Folded
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w l N M R C : ℕ}
variable {q B δ α ε ρ x : ℝ}
open Binary

theorem LargeField.width_square (hl : LargeField K l δ)
    (hp : l^19 ≤ p) (hd : 0 < δ) (hu : δ < 1) :
    widthCount K (l^9)^2 ≤ p := by
  have ha := hl.large
  have h₁ := direction_density K hd (by omega) hl.density hp
  have h₂ : (1:ℝ) ≤ 2^(K+1) := one_le_pow₀ (by norm_num)
  have h₃ : (widthCount K (l^9):ℝ)^2 ≤ p := by
    have h₄ := mul_le_mul_of_nonneg_left h₂
      (by positivity : 0 ≤ 2*((widthCount K (l^9):ℝ)^2+1))
    linarith only [h₄,h₁,sq_nonneg (widthCount K (l^9):ℝ),
      mul_le_mul_of_nonneg_right hu.le (Nat.cast_nonneg (α:=ℝ) p)]
  exact_mod_cast h₃

theorem LargeField.tests (hl : LargeField K l δ)
    (hp : l^19 ≤ p) (hd : 0 < δ) (hu : δ < 1) (hk : 0 < K) :
    (widthCount K (l^9)*rows p K)^2 ≤ p^3 := by
  obtain ⟨_,hr,_⟩ := rounding hk (hl.windows.trans (hl.powers hp).1)
  have h₁ : rows p K ≤ p := (Nat.le_mul_of_pos_left _ hk).trans (hr.trans (Nat.sub_le ..))
  rw [mul_pow,show p^3 = p*p^2 by ring]
  exact Nat.mul_le_mul (hl.width_square hp hd hu) (Nat.pow_le_pow_left h₁ _)

variable [Fact p.Prime] {γ : ZMod p}
  {e : Fin ((l^19)^(K+1)) → Point p K} {f : Fin (p^degreeCount K) → Vec p (degreeCount K)}

theorem LargeField.marks (hl : LargeField K l δ) (hk : 10 ≤ K)
    (hd : 0 < δ) (hu : δ < 1) (hp : l^19 ≤ p) (hp' : p ≤ 2*l^19)
    (hg : IsPrimitiveRoot γ (p-1)) (he : Injective e) (hf : Injective f) :
    p*(∑ b, (explicitAlphabet (l^9) γ e f b).card^2) ≤ (2^(K+1)*(l^19)^(K+1))^2 := by
  have h₁ := Nat.pow_le_pow_left hp' (K+1)
  rw [mul_pow] at h₁
  have hb := hl.base hk hp h₁ hg he hf
  have hm := hb.marking (by omega) rfl
  have h₂ : (directions p (widthCount K (l^9))).card^2 ≤ p :=
    (Nat.pow_le_pow_left (card_image_le.trans_eq (card_range _)) _).trans
      (hl.width_square hp hd hu)
  calc
    _ ≤ p*(p*p^(2*K)) := Nat.mul_le_mul_left _
      (hm.trans (Nat.mul_le_mul_right _ h₂))
    _ = (p^(K+1))^2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left h₁ _

end
end Flagship.Folded
