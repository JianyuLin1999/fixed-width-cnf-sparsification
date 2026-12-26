import SplitLinear

/-!
# The two possible costs of the second row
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

theorem low_pair (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : x ≤ 7/5) (hy : y ≤ 7/5)
    (hp : (2-y)*a ≤ C/4) (hq : (2-x)*b ≤ C/4) :
    a + x*b ≤ C := by
  linarith [mul_le_mul_of_nonneg_right hx hb,mul_le_mul_of_nonneg_right hy ha]

theorem mixed_pair (hb : 0 ≤ b) (hx : x ≤ 7/5)
    (hp : a ≤ C/2) (hq : (2-x)*b ≤ (C*(5/3)/2)/4) :
    a + x*b ≤ C := by
  linarith [mul_le_mul_of_nonneg_right hx hb,mul_nonneg (by norm_num : (0:ℝ) ≤ 1) hb]

theorem Family.thin (h : Family W w f T) (p : Match f J P Q)
    (hi : i ∈ J) (hip : i ∉ P) (hiq : i ∉ Q)
    (hu : left W w f T J ≤ m+2/5)
    (hy : 7/5 < extra W w f J Q) :
    (2-extra W w f J P)*Q.card ≤ ((2:ℝ)^m*(5/3)/2)/4 := by
  let t := max 0 (2+2/5-extra W w f J Q)
  have h₀ : 0 ≤ t := le_max_left _ _
  have ht : t < 1 := max_lt (by norm_num) (by linarith)
  have hh : left W w f T Q ≤ m+t-((↑(1:ℕ):ℝ)+1) := by
    have hh := left_drop (W:=W) (w:=w) (T:=T) p.second le_rfl
    have ht' : 2+2/5-extra W w f J Q ≤ t := le_max_right _ _
    push_cast
    linarith
  have he := (h.step p hi hip hiq (h.prior J t h₀ ht) ht
    (zero_le_one.trans (line_one h₀)) hh).2
  rw [pow_one] at he
  exact he.trans (by
    have ha : line t ≤ 5/3 := by unfold line; linarith
    linarith [mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (2:ℝ)^m)])

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
