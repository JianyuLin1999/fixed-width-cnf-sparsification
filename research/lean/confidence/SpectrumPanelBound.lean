import SpectrumPanelUpper
import SpectrumPanelLower

/-!
# Two-sided estimates for either convention on the price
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

theorem panel_bound (hr : 1 ≤ r) (hT : 0 ≤ T) (hh : 12 ≤ h) (hr' : r ≤ 2^h)
    (hk : 1 ≤ k) (hd : 0 < δ) (hd' : δ ≤ 1/16) (hδ : (k:ℝ)*(4*δ^2)+δ ≤ 1)
    (hx : δ ≤ x) (hx' : x ≤ 1) (hn : ∀ u, ¬ Relaxed r T x (k+1) u)
    (hu : 2*(T+δ) ≤ M) (hC : Controlled r M L a) (ha : 0 < a)
    (ht : 0 < t) (hl : 4*L ≤ t) (strict : Bool) :
    |exp (t*T) * worst r T t strict - envelope r k T t| ≤
      expense h k a t δ + (k:ℝ)^2 * exp (-(t/4)) := by
  have h₁ : exp (t*T) * worst r T t strict ≤ envelope r k T t + expense h k a t δ := by
    rcases hT.eq_or_lt with hT|hT
    · subst T
      have h₀ := (Panel.base hr (le_refl 0)).score_le le_rfl hk ht.le
      rw [zero_worst hr ht,mul_zero,exp_zero,one_mul]
      refine le_trans ?_ (le_add_of_nonneg_right (expense_nn h k a δ ht.le))
      simpa [score] using h₀
    rw [←le_div_iff₀' (exp_pos _)]
    refine dominate hr hT ht strict ?_
    intro W H q hq hH hc
    rw [le_div_iff₀' (exp_pos _)]
    refine panel_weighted (fun _ => hq) hr hH hc hT.le hh hr' hk hd hd' hδ ?_ hu hC ha ht hl
    intro hp
    obtain ⟨u,hh'⟩ := approximate (fun _ => hq) hH hc hT.le hx' (shrink_pack hp hx)
    exact hn u hh'
  have h₂ := envelope_lower hr hT hk ht strict
  have h₃ : 0 ≤ (k:ℝ)^2 * exp (-(t/4)) := by positivity
  rw [abs_le]
  constructor <;> linarith [expense_nn h k a δ ht.le]

end
end Flagship.Containers.Routing.Precision.Spectrum
