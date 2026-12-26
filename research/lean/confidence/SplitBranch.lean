import SplitPrior
import SplitFactor

/-!
# Bounds on each of two disjoint rows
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

theorem Family.step (h : Family W w f T) (p : Match f J P Q)
    (hi : i ∈ J) (hip : i ∉ P) (hiq : i ∉ Q)
    (ih : Prior W w f T J t C) (ht : t < 1) (hc : 0 ≤ C)
    (hu : left W w f T Q ≤ m+t-(k+1)) :
    (Q.card:ℝ) ≤ ((2:ℝ)^m*C/2^k)/2 ∧
    (2-extra W w f J P)*Q.card ≤ ((2:ℝ)^m*C/2^k)/4 := by
  constructor
  · have ha := h.translate ih ht p.second.sub p.second.ne (m:=m) (k:=k+1)
      (by push_cast;exact hu)
    exact ha.trans_eq (by rw [pow_succ]; ring)
  apply h.loss p hi hip hiq (by positivity)
  intro R hr
  have he : R ⊂ J := ssubset_trans hr.sub p.second.sub
  have ha := h.translate ih ht he hr.ne (m:=m) (k:=k+2)
    (by push_cast; linarith [h.price_drop hr])
  exact ha.trans_eq (by rw [pow_add]; ring)

theorem Family.advance (h : Family W w f T) (p : Match f J P Q)
    (hi : i ∈ J) (hip : i ∉ P) (hiq : i ∉ Q)
    (ih : Prior W w f T J t C) (ht : t < 1) (hc : 0 ≤ C)
    (hy : extra W w f J P ≤ extra W w f J Q)
    (hu : left W w f T J - extra W w f J P ≤ m+t-(k+1)) :
    (J.card:ℝ) ≤ (2:ℝ)^m * (factor (extra W w f J P) * (C/2^k)) := by
  have ha := (h.step p.symm hi hiq hip ih ht hc
    ((left_drop p.first le_rfl).trans hu)).1
  have ⟨hb,he⟩ := h.step p hi hip hiq ih ht hc ((left_drop p.second hy).trans hu)
  have h₁ := (h.sides p).trans (factor_bound (h.gain p.first) ha hb
    (by positivity) (by linarith))
  refine h₁.trans_eq ?_
  ring

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
