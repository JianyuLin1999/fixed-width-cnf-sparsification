import DyadFee
import DyadExpose

/-!
# Rank-two avoidance at an arbitrary cost
-/
namespace Flagship.Containers.Routing.Precision.Dyad
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}
variable {σ θ η ρ θ₀ B₁ U₀ α₀ b₀ x₀ : ℝ} {y₀ : V}
open Real

theorem line_bound {H : Graph V} {W : Finset V} {t T : ℝ} (hr : ranked H W 2) (hw : ∀ v, 0 < w v)
    (hm : 100 ≤ M) (hz : 0 < z) (hz' : z ≤ 1/16) (hM : 10000 ≤ M*z^2)
    (ht : M^4/2 ≤ t) (ht' : t ≤ M^4) (hc : Costly H w T) (hT : 0 < T) :
    tariff M z t * T ≤ Dloss H W w t := by
  have hm0 : 0 < M := by linarith
  have h0 : 0 < M^4/2 := by positivity
  let F := fun u => Dloss H W w u - tariff M z u * T
  let g := fun u => speed H W w u - (1+1/M^2)*T
  have hd : ∀ u ∈ Set.Icc (M^4/2) t, HasDerivAt F (g u) u := by
    intro u hu
    exact (Profile.derivative hr.base (h0.trans_le hu.1) (fun v _ => hw v)).sub
      ((slope_line M z u).mul_const T)
  by_contra! hx
  obtain ⟨u,⟨hu,hu'⟩,he,hs⟩ := descending (F:=F) (g:=g) ht
    (sub_nonneg.mpr (initial hr hw hm hz hc hT.le)) (sub_neg.mpr hx) hd
  have hu0 := h0.trans_le hu
  have hi := hu'.trans ht'
  have hw₀ := (Profile.safe hr.base hu0.le (fun v _ => hw v)).2
  have hv : Dloss H W w u < (u-fee M z u)*T := sub_neg.mp he
  have ha : 0 ≤ u-fee M z u :=
    (pos_of_mul_pos_left (hw₀.trans_lt hv) hT.le).le
  have hb : Exposed H W w u (fee M z u) := by
    refine expose hr hw hu0.le hc ha hv ?_
    intro U hU G hG x hC hx'
    exact line_bound hG hw hm hz hz' hM hu hi hC hx'
  exact (obstruction hr hw hm hz hz' hM hu hi (fee_floor hi z)
    (sub_nonneg.mp ha) hb hc hT).not_ge (sub_neg.mp hs).le
termination_by #W

theorem uniform (hr : ranked H W 2) (hw : ∀ v, 0 < w v)
    (hm : 100 ≤ M) (hz : 0 < z) (hz' : z ≤ 1/16) (hM : 10000 ≤ M*z^2)
    (hc : Costly H w T) (hT : 0 ≤ T) :
    survive H W w (M^4) ≤ exp (-((M^4-log 2-4*z)*T)) := by
  have hp := Profile.safe hr.base (show 0 ≤ M^4 by positivity) (fun v _ => hw v)
  rw [←log_le_log_iff hp.1 (exp_pos _),log_exp]
  rcases hT.eq_or_lt with hT'|hT'
  · rw [←hT',mul_zero,neg_zero]
    exact neg_nonneg.mp hp.2
  have ht : M^4/2 ≤ M^4 := by linarith [show 0 ≤ M^4 by positivity]
  have ha := line_bound hr hw hm hz hz' hM ht le_rfl hc hT'
  simp only [tariff,fee,sub_self,zero_mul,add_zero,Dloss] at ha
  linarith

end
end Flagship.Containers.Routing.Precision.Dyad
