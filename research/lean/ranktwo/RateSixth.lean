import RateSpeed

/-!
# A uniform lower coefficient of order six at the origin
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

theorem short_bonus {H : Graph V} {W : Finset V} {t T : ℝ}
    (hr : ranked H W 2) (hw : ∀ i, 0 < w i) (hc : Costly H w T)
    (ht : Regime K t) (ha : 1/K ≤ a) (ha' : a ≤ t) (hs : t ≤ 1) :
    bonus H W w t (shortSlope K*(t-a)) T ≤ Dloss H W w t := by
  let F := fun u => Dloss H W w u - bonus H W w u (shortSlope K*(u-a)) T
  let g := fun u => speed H W w u - (2/(2+rate u 1)*T + shortSlope K*rho H w W)
  have h₀ : 0 < a := (one_div_pos.mpr ht.pos).trans_le ha
  have hi : 0 ≤ F a := by
    simpa only [F,bonus,sub_self,mul_zero,zero_mul,add_zero,sub_nonneg] using
      loss hr hw h₀.le hc
  have hd : ∀ u ∈ Set.Icc a t, HasDerivAt F (g u) u := by
    intro u hu
    have hv := h₀.trans_le hu.1
    have hy := (((hasDerivAt_id' u).sub_const a).const_mul (shortSlope K)).mul_const (rho H w W)
    rw [mul_one] at hy
    exact (Profile.derivative hr.base hv (fun v _ => hw v)).sub
      (((curve_d hv).mul_const T).add hy)
  by_contra! hx
  obtain ⟨u,hu,h₁,h₂⟩ := descending ha' hi (sub_neg.mpr hx) hd
  have hb : Regime K u := ⟨ht.large,ha.trans hu.1,hu.2.trans ht.high⟩
  have he : Control H W w u (shortSlope K*(u-a)) := by
    refine inherit_bonus hr hw hb.time (short_small hb (hu.2.trans hs) h₀.le hu.1).nn hc (sub_neg.mp h₁) ?_
    intro U hU G hG x hC
    exact short_bonus hG hw hC hb ha hu.1 (hu.2.trans hs)
  exact (sub_neg.mp h₂).not_ge (short_speed hr hw hc hb h₀.le hu.1 (hu.2.trans hs) he)
termination_by #W


def shortConstant : ℝ := exp (-8) / 3072000000000

theorem shortConstant_pos : 0 < shortConstant := by unfold shortConstant; positivity

theorem sixth_lower (hr : ranked H W 2) (hw : ∀ v, 0 < w v) (ht : 0 < t)
    (hs : t ≤ 1) (hc : Costly H w T) :
    shortConstant * t^6 * rho H w W ≤ slack H W w t T := by
  have ha : 1/(2/t) = t/2 := by field_simp
  have hk : 2 ≤ 2/t := (le_div_iff₀ ht).mpr (by linarith)
  have hv : Regime (2/t) t := ⟨hk,by linarith,by linarith⟩
  have hu := short_bonus hr hw hc hv ha.le (by linarith) hs
  have he : shortSlope (2/t) * (t-t/2) = shortConstant*t^6 := by
    unfold shortSlope spare shortEvidence shortConstant
    field_simp
    ring
  rw [bonus,he] at hu
  exact le_sub_iff_add_le'.mpr hu

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
