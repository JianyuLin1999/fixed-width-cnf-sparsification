import PivotalBarrier

/-!
# Upper bounds for the same one-round method
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Pivotal
open Shadow
variable {X Z D : Finset V} {c w : ℝ} {f : Finset V → ℝ}

theorem avg_law (H : Graph V) (W : Finset V) (q a : ℝ) :
    avg H W q (odds a) =
      law W a (fun X => okay H X * bill q (live H X)) / accept W a (Legal H) := by
  change _ = _ / law W a (okay H)
  rw [avg,law,law,div_div_div_cancel_right₀ (by positivity : Real.exp a ^ W.card ≠ 0)]

theorem avg_nn (hq : 0 ≤ q) (hw : 0 ≤ w) (H : Graph V) (W : Finset V) :
    0 ≤ avg H W q w := by
  have h (X : Finset V) : 0 ≤ okay H X := by unfold okay; split <;> norm_num
  unfold avg op
  refine div_nonneg (sum_nonneg fun X _ => mul_nonneg (by positivity) (mul_nonneg (h X) ?_))
    (sum_nonneg fun X _ => mul_nonneg (by positivity) (h X))
  rw [bill_sum]
  exact sum_nonneg fun _ _ => by positivity

theorem avg_rate (hr : ranked H W r) (hr' : 0 < r) (hq : 0 ≤ q)
    (hb : 0 < b) (ha : b ≤ a) :
    r * avg H W q (odds a) ≤ b * (Real.exp (r*q/b)-1) * instant H W a := by
  have hf : Based H W := fun E he => ⟨(hr E he).1,(hr E he).2.1⟩
  have ha' := hb.trans_le ha
  have hw : b ≤ odds a := ha.trans (by unfold odds; linarith [Real.add_one_le_exp a])
  have hw' := hb.trans_le hw
  have h := law_mono (W:=W) ha'.le
    (fun Z _ => bound_power (size_core hr Z) hr' hb hw hq)
  rw [law_scale,law_scale,←moment hf ha' q,core_total hf ha'] at h
  have hz : 0 < accept W a (Legal H) :=
    (log_okay (fun E he => (hf E he).1) ha'.le W).1
  rw [avg_law,←mul_div_assoc,div_le_iff₀ hz]
  apply le_of_mul_le_mul_left _ hw'
  rw [←mul_assoc,mul_comm (odds a) (r:ℝ)]
  exact h.trans_eq (by ring)

theorem mean_interval (hr : ranked H W r) (hr' : 0 < r) (hq : 0 ≤ q)
    (hb : 0 < b) (ht : b < t) :
    ∃ a : ℝ, b < a ∧ a < t ∧ (t-b) * r * avg H W q (odds a) ≤
      b * (Real.exp (r*q/b)-1) * (loss (odds t) H W - loss (odds b) H W) := by
  have hf (u) (hu : b ≤ u) := loss_rate (fun E he => (hr E he).1) (hb.trans_le hu) W
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope
    (fun x => loss (odds x) H W) (instant H W) ht
    (fun x hx => (hf _ hx.1).continuousAt.continuousWithinAt)
    (fun x hx => hf x hx.1.le)
  have hp := avg_rate hr hr' hq hb hu.1.le
  refine ⟨u,hu.1,hu.2,?_⟩
  rw [he,←mul_div_assoc] at hp
  rw [mul_assoc,mul_comm]
  exact (le_div_iff₀ (sub_pos.mpr ht)).mp hp

end Pivotal

end
end Flagship.Containers.Routing
