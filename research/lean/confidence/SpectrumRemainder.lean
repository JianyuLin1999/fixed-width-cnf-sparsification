import SpectrumBounded
import SpectrumBad

/-!
# Two exposures with a variable tolerance and a fixed prefactor
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

theorem Controlled.bad (h : Controlled r M L a) (hr : 1 ≤ r)
    (hw : ∀ v, 0 < w v) (hH : ranked H W r)
    (hx : ¬ Good H w T δ X) (hT : 0 ≤ T) (hd : 0 < δ)
    (hu : 2*(T+δ) ≤ M) (ht : 0 < t) (hl : L ≤ t/2) :
    mean W w t (fun Y => okay H (X ∪ Y)) ≤ okay H X * (a * exp (-(t*(T+δ)))) := by
  by_cases hx' : Legal H X
  · rw [okay,if_pos hx',one_mul]
    have hc : Costly (live H X) (fun v => 2 * w v) (2 * (T+δ)) :=
      Classical.byContradiction fun hc => hx ⟨hx',hc⟩
    refine le_trans (project hw ht.le (H:=H) (A:=live H X)
      (fun _ _ => live_legal)) ?_
    rw [←rescale W (live H X) w t (by norm_num : (0:ℝ) < 2)]
    have hb := h.bound hr (fun v => mul_pos (by norm_num : (0:ℝ) < 2) (hw v))
      (live_rank hH X) hc (by positivity) hu (by positivity) hl
    rwa [show t/2*(2*(T+δ)) = t*(T+δ) by ring] at hb
  rw [Precision.absent hx',okay,if_neg hx',zero_mul]

theorem Controlled.rest (h : Controlled r M L a) (hr : 1 ≤ r) (ha : 0 < a)
    (hw : ∀ v, 0 < w v) (hH : ranked H W r)
    (hc : Costly H w T) (hT : 0 ≤ T) (hd : 0 < δ)
    (hu : 2*(T+δ) ≤ M) (ht : 0 < t) (hl : 4*L ≤ t)
    (hn : A.card ≤ n) (hm : ∀ X, Good H w T δ X → ∃ B ∈ A, Disjoint B X) :
    exp (t*T) * mean W w t (left H A) ≤ 2^n * a^2 * exp (-(t*(δ/2))) := by
  have ht' : 0 < t/2 := by positivity
  let c := a * exp (-(t/2*(T+δ)))
  have h₁ := h.bound hr hw hH hc hT (by linarith) ht' (by linarith)
  have hh : mean W w t (left H A) ≤ 2^n * (c * survive H W w (t/2)) := by
    conv_lhs => rw [show t = t/2+t/2 by ring]
    refine (prob_left H A W hw ht'.le hn).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [survive,←Profile.times]
    apply Profile.monotone ht'.le (fun v _ => (hw v).le)
    intro X _
    rw [mul_comm c]
    split
    next h' =>
      apply h.bad hr hw hH _ hT hd hu ht' (by linarith)
      intro hx
      obtain ⟨B,hb,hB⟩ := hm X hx
      exact h' B hb hB
    exact mul_nonneg (okay_nn _ _) (show 0 ≤ c by unfold c; positivity)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ c by unfold c; positivity)
  refine (mul_le_mul_of_nonneg_left (hh.trans
    (mul_le_mul_of_nonneg_left h₂ (by positivity))) (exp_pos _).le).trans_eq ?_
  have he : exp (t*T) * exp (-(t/2*(T+δ))) * exp (-(t/2*T)) = exp (-(t*(δ/2))) := by
    rw [←exp_add,←exp_add]; congr 1; ring
  unfold c
  rw [←he]
  ring

end
end Flagship.Containers.Routing.Precision.Spectrum
