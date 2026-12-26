import SplitCross
import SplitScalar

/-!
# A real-exponent bound from the unit condition alone
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}

theorem Family.binary (h : Family W w f T) (J : Finset I) :
    (J.card:ℝ) ≤ (2:ℝ)^(left W w f T J) := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    by_cases hc : 1 < J.card
    · obtain ⟨P,Q,p,hy⟩ := h.oriented hc
      let x := extra W w f J P
      have hx : 1 ≤ x := h.gain p.first
      have ha := (ih P p.first.sub).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
          (left_drop (T:=T) p.first (le_refl x)))
      have hb := (ih Q p.second.sub).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
          (left_drop (T:=T) p.second hy))
      refine (h.sides p).trans (le_trans ?_ (basic hx))
      change (P.card:ℝ) + x*Q.card ≤ _
      linarith [mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ x)]
    by_cases he : J.Nonempty
    · have hu : (J.card : ℝ) ≤ 1 := by exact_mod_cast le_of_not_gt hc
      exact hu.trans (Real.one_le_rpow (by norm_num) (h.remaining he))
    simp only [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
    positivity

theorem Family.product (h : Family W w f T) (p : Match f J P Q)
    (hx : extra W w f J P ≤ extra W w f J Q) :
    (J.card:ℝ) ≤ (1+extra W w f J P)*(2:ℝ)^(left W w f T J-extra W w f J P) := by
  let x := extra W w f J P
  have ha := (h.binary P).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (left_drop (T:=T) p.first (le_refl x)))
  have hb := (h.binary Q).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (left_drop (T:=T) p.second hx))
  have hx₀ : 0 ≤ x := zero_le_one.trans (h.gain p.first)
  refine (h.sides p).trans ?_
  change (P.card:ℝ)+x*Q.card ≤ (1+x)*(2:ℝ)^(left W w f T J-x)
  linarith [mul_le_mul_of_nonneg_left hb hx₀]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
