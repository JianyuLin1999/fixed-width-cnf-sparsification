import PivotalAverage

/-!
# Upper and lower estimates compared at the same level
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

theorem mean_trade (hr : ranked H W r) (hr' : 0 < r) (hq : 0 < q)
    (hx : 0 < x) (hc : 0 < c) (hp : (r+c*(Real.exp x-1))*q ≤ x*p) :
    ∃ w : ℝ, 0 ≤ w ∧ w ≤ odds p ∧ c * avg H W q w ≤ loss (odds p) H W := by
  have hf : Based H W := fun E he => ⟨(hr E he).1,(hr E he).2.1⟩
  have he := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  let b := r*q/x
  have hb : 0 < b := by unfold b; positivity
  have ht : b < p := by
    rw [show b = r*q/x from rfl,div_lt_iff₀ hx]
    linarith [mul_pos (mul_pos hc he) hq]
  obtain ⟨a,ha,ha',hu⟩ := mean_interval hr hr' hq.le hb ht
  have heq : r*q/b = x := by unfold b; field_simp
  rw [heq] at hu
  have hd : b*(Real.exp x-1)*c ≤ (p-b)*r := by
    unfold b
    field_simp
    nlinarith
  have hw₀ : 0 ≤ odds a := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (hb.trans ha).le)
  have hw := avg_nn hq.le hw₀ H W
  refine ⟨odds a,hw₀,by unfold odds; linarith [Real.exp_lt_exp.mpr ha'],le_of_mul_le_mul_left ?_ (mul_pos hb he)⟩
  rw [←mul_assoc]
  exact ((mul_le_mul_of_nonneg_right hd hw).trans hu).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (loss_positive_base hf hb.le)) (mul_pos hb he).le)

theorem method (hr : 0 < r) (hc : 0 < c) (hb : 0 < b)
    (hx : 0 < x) (ht : (r+b*(Real.exp x-1))*c ≤ x) :
    MeanBound r c b := by
  intro n H W hR p hp _ _
  exact mean_trade hR hr (mul_pos hp hc) hx hb
    (by linarith [mul_le_mul_of_nonneg_right ht hp.le])

theorem weak_floor (hr : 0 < r) (hc : 0 < c) (h : MeanBound r c 1) :
    (r:ℝ) / Real.log (1+r) - 1 ≤ 1/c := by
  have hu := necessary hr hc one_pos h
  have hl : 0 < Real.log (1+r) := Real.log_pos (by simp [hr])
  have he : (1+c)^r ≤ 1+r := by linarith
  have ht := Real.log_le_log (by positivity) he
  rw [Real.log_pow] at ht
  have hh := Real.one_sub_inv_le_log_of_pos (show 0 < 1+c by positivity)
  have hn : c/(1+c) ≤ Real.log (1+c) := by
    rwa [show c/(1+c) = 1-(1+c)⁻¹ by field_simp;ring]
  have hx := (mul_le_mul_of_nonneg_left hn (show (0:ℝ) ≤ r by positivity)).trans ht
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hx
  rw [sub_le_iff_le_add,div_le_iff₀ hl]
  field_simp
  linarith

end Pivotal

end
end Flagship.Containers.Routing
