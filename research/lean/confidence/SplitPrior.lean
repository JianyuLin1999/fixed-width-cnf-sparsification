import SplitBinary
import SplitLoss

/-!
# Translating estimates by integral numbers of units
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

def Prior (W : Finset V) (w : V → ℝ) (f : I → Finset V) (T : ℝ) (J : Finset I)
    (t C : ℝ) : Prop :=
  ∀ R, R ⊂ J → R.Nonempty → ∀ m : ℕ, left W w f T R ≤ m+t →
    (R.card:ℝ) ≤ (2:ℝ)^m*C

theorem Family.translate (h : Family W w f T) (ih : Prior W w f T J t C) (ht : t < 1)
    (hs : P ⊂ J) (hn : P.Nonempty) (hl : left W w f T P ≤ m + t - k) :
    (P.card:ℝ) ≤ (2:ℝ)^m*C/2^k := by
  have h₁ : k ≤ m := by
    by_contra! hh
    have h₂ : (m:ℝ)+1 ≤ k := by exact_mod_cast hh
    linarith [h.remaining hn]
  have hh := ih _ hs hn (m-k) (by rw [Nat.cast_sub h₁];linarith)
  apply (le_div_iff₀ (by positivity)).mpr
  refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (2:ℝ)^k)).trans_eq ?_
  rw [mul_right_comm,←pow_add,Nat.sub_add_cancel h₁]

theorem Family.far (h : Family W w f T) (p : Match f J P Q)
    (hy : extra W w f J P ≤ extra W w f J Q)
    (hh : left W w f T J ≤ m+t) (h₀ : 0 ≤ t) (hu : t ≤ 1)
    (hx : 2+t ≤ extra W w f J P) : (J.card:ℝ) ≤ (2:ℝ)^m := by
  refine (h.product p hy).trans ((tangent (by linarith) hx).trans ?_)
  have h₁ : (2:ℝ)^(left W w f T J - (2+t)) ≤ (2:ℝ)^((m:ℝ)-2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h₂ := mul_le_mul (show (1:ℝ)+(2+t) ≤ 4 by linarith) h₁ (by positivity) (by norm_num)
  refine h₂.trans_eq ?_
  rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2),Real.rpow_natCast]
  norm_num
  ring

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
