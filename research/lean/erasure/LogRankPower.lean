import LogRankIntensity

/-!
# The exact Bernoulli intensity and the base one minus p
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

theorem full_weight {w : V → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hr : ranked H W r) (h₁ : 1 ≤ r) (ht : scale r ≤ t)
    (hx : 0 ≤ x) (hc : Precision.Costly H w x) :
    Profile.survive H W w t ≤ exp (-(coefficient (5/12) r t*t*x)) := by
  rcases hx.eq_or_lt with he|he
  · rw [←he,mul_zero,neg_zero,exp_zero,Profile.survive,←Profile.fixed W w t 1]
    exact Profile.monotone ((scale_pos r).le.trans ht) (fun i _ => hw i)
      (fun X _ => by unfold okay; split <;> norm_num)
  exact weighted hw hr h₁ ht he hc

theorem power_avoidance (hr : ranked H W r) (h₁ : 1 ≤ r) (hq : 0 < q)
    (hp : p < 1) (ht : scale r ≤ -log (1-p)/q)
    (hx : 0 ≤ x) (hh : Heavy q x H) :
    coin W p (okay H) ≤ (1-p)^(coefficient (5/12) r (-log (1-p)/q)*x/q) := by
  classical
  have hu := full_weight (w:=fun _ => q) (fun _ => hq.le) hr h₁ ht hx
    (Precision.lower (fun _ => hq) hh)
  rw [Profile.survive,Profile.constant_weight,div_mul_cancel₀ _ hq.ne'] at hu
  rw [Precision.Dyad.bernoulli_law hp,rpow_def_of_pos (sub_pos.mpr hp)]
  refine hu.trans_eq ?_
  congr 1
  ring

end
end Flagship.Containers.Routing.Erasure
