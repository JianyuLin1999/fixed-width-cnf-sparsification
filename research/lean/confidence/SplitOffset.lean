import SplitThin

/-!
# A disjoint pair with only one low-cost side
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
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

theorem offset_estimate (hc : 0 ≤ C) (hb : 0 ≤ b)
    (hx : x ≤ 13/9) (ha : a ≤ C/2) (hp : (2-y)*a ≤ C/4)
    (hs : s < 1) (hs' : s = max 0 (2+4/9-y))
    (hq : (2-x)*b ≤ C*curve s/8) : a + x*b ≤ C := by
  have h₁ := mul_le_mul_of_nonneg_right hx hb
  rcases le_total y (149/100) with hy|hy
  · have h₂ := mul_le_mul_of_nonneg_left (curve_top hs.le) hc
    by_cases hn : 0 ≤ a
    · linarith [mul_le_mul_of_nonneg_right hy hn]
    linarith
  have hu : s ≤ 43/45 := by
    rw [hs']
    exact max_le (by norm_num) (by linarith)
  have hl : curve s ≤ 307/200 := by
    unfold curve
    exact max_le (by linarith) (by linarith)
  linarith [mul_le_mul_of_nonneg_left hl hc]

theorem Family.offset (h : Family W w f T) (p : Match f J P Q)
    (ih : Prior W w f T J (4/9) 1)
    (hu : left W w f T J ≤ m+4/9) (hi : i ∈ J) (hip : i ∉ P) (hiq : i ∉ Q)
    (hx : extra W w f J P ≤ 13/9) (hy : 13/9 < extra W w f J Q) :
    (J.card:ℝ) ≤ (2:ℝ)^m := by
  have h₁ := h.step p.symm hi hiq hip ih (by norm_num) zero_le_one
    (m:=m) (k:=0) (by norm_num; linarith [h.price_drop p.first])
  simp only [pow_zero,div_one,mul_one] at h₁
  obtain ⟨s,ha,hb,he,hc⟩ := h.slim hu p.second (by linarith)
  have h₂ := h.loss p hi hip hiq (b:=(2:ℝ)^m*curve s/8) (by
    have : 0 < curve s := lt_of_lt_of_le one_pos (curve_one ha)
    positivity) hc
  exact (h.sides p).trans (offset_estimate (by positivity) (by positivity) hx
    h₁.1 h₁.2 hb he h₂)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
