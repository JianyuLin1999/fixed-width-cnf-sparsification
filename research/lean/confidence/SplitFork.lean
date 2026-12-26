import SplitThin

/-!
# Two inexpensive sides and a third overlapping row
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

theorem Family.fork (h : Family W w f T) (p : Match f J P Q)
    (ih : Prior W w f T J (4/9) 1)
    (hu : left W w f T J ≤ m+4/9) (hi : i ∈ J) (hip : i ∉ P) (hiq : i ∉ Q)
    (hx : extra W w f J P ≤ 13/9) (hy : extra W w f J Q ≤ 13/9)
    (hs : Q.card ≤ P.card) : (J.card:ℝ) ≤ (2:ℝ)^m := by
  have hn := mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α:=ℝ) Q.card)
  have he := h.sides p
  by_cases hh : ∃ R, RowAt f J R ∧ Disjoint P R ∧ i ∈ R ∧ extra W w f J R ≤ 13/9
  · obtain ⟨R,hr,hd,hri,hz⟩ := hh
    have ha := h.alternatives p hu (by norm_num) ih hr hd hri hiq
      (by linarith) (by linarith)
    linarith [show (Q.card:ℝ) ≤ P.card by exact_mod_cast hs,show 0 < (2:ℝ)^m by positivity]
  have h₁ := h.trace_bound p.first p.second.sub.1 p.apart hi hip
    (b:=(2:ℝ)^m*(25/16)/8) (by
      intro R hr hd hri
      exact h.other_side hu hr hri hiq p.second (by
        have : 13/9 < extra W w f J R :=
          lt_of_not_ge fun e => hh ⟨R,hr,hd,hri,e⟩
        linarith))
  have h₂ := h.step p.symm hi hiq hip ih (by norm_num) zero_le_one
    (m:=m) (k:=0) (by norm_num; linarith [h.price_drop p.first])
  simp only [pow_zero,div_one,mul_one] at h₂
  linarith [h₂.2,mul_le_mul_of_nonneg_right hy (Nat.cast_nonneg (α:=ℝ) P.card),
    show 0 < (2:ℝ)^m by positivity]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
