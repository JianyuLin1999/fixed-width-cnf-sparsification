import BoxAllocation

/-!
# Tuning one stage with arbitrarily little site overhead
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
open Real


theorem dial {t : State} {P α : ℝ} (hk : 1 ≤ k) (hc : Trade k t η c P)
    (hP : 0 < P) (hx : 0 < x) (hxy : x < y)
    (hp : (k:ℝ) ≤ (t.θ-2*η)*P*x)
    (hα : t.rate*(t.θ+η)*y < k*α) (hα' : α < 1) (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∃ s b m : ℕ, Feasible k s b m t η c ∧
      (k:ℝ)*L ≤ wage k s t η * P ∧ (s:ℝ)*m ≤ exp (δ*L) ∧
      (b:ℝ) ≤ exp (((α+1)/2)*L) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have ht := hc.eta
  have hy : 0 < y := hx.trans hxy
  have hrate := mul_pos (mul_pos t.lpos (add_pos t.θ_pos ht)) hy
  have hal : 0 < α := pos_of_mul_pos_right (hrate.trans hα) hk'.le
  obtain ⟨a,ha,h₁,h₂,h₃⟩ : ∃ a : ℝ, 0 < a ∧ 3*a ≤ δ ∧ (k:ℝ)*(2*a) ≤ α ∧
      (k:ℝ)*(2*a) + t.rate*(t.θ+η)*y ≤ k*α := by
    obtain ⟨a,ha,h⟩ := exists_between (show (0:ℝ) <
        min (δ/3) (min (α/(2*k)) ((k*α-t.rate*(t.θ+η)*y)/(2*k))) by
      have hh := sub_pos.mpr hα
      positivity)
    rw [lt_min_iff,lt_min_iff,lt_div_iff₀ (by positivity),lt_div_iff₀ (by positivity),
      lt_div_iff₀ (by positivity)] at h
    exact ⟨a,ha,by linarith [h.1],by linarith [h.2.1],by linarith [h.2.2]⟩
  filter_upwards [scale_root hk hx hxy (t.rate*y/(a/2)),scale_nat ha (by linarith : a < 2*a),
    scale_nat hal (by linarith : α < (α+1)/2),small_site (t:=t) (y:=y) hk ha,
    eventually_gt_atTop (0:ℝ),eventually_ge_atTop (1/(η^3*x))] with L hs hm hb ht hl hd
  obtain ⟨s,hs,hy',hs₀,hs₁⟩ := hs
  obtain ⟨m,hm,hm₀,hm₁⟩ := hm
  obtain ⟨b,_,hb₀,hb₁⟩ := hb
  have hf := ht s m hs hs₁ hy' hm₀ hm₁
  rw [div_le_iff₀ (by positivity)] at hd
  have he : 1 ≤ η^3 * (s:ℝ)^k := by
    linarith [mul_le_mul_of_nonneg_left hs₀ (pow_nonneg hc.eta.le 3)]
  refine ⟨s,b,m,fit_tables hc hl hs he hm hf.1 hm₁ hb₀ h₂ hs₁ h₃,?_,
    hf.2.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right h₁ hl.le)),hb₁⟩
  have hz := mul_pos (sub_pos.mpr hc.slack) hP
  unfold wage
  linarith [mul_le_mul_of_nonneg_left hs₀ hz.le,mul_le_mul_of_nonneg_right hp hl.le]

def tuned (k : ℕ) (t : State) (η c P : ℝ) :=
  ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ δ : ℝ, 0 < δ →
    ∀ᶠ L : ℝ in atTop, ∃ s b m : ℕ, Feasible k s b m t η c ∧
      (k:ℝ)*L ≤ wage k s t η * P ∧ (s:ℝ)*m ≤ exp (δ*L) ∧ (b:ℝ) ≤ exp (r*L)

theorem tune {t : State} {P : ℝ} (hk : 1 ≤ k) (hc : Trade k t η c P) :
    tuned k t η c P := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hrate := mul_pos t.lpos (add_pos t.θ_pos hc.eta)
  have he := hrate.trans hc.price
  have hP := pos_of_mul_pos_right he (sub_pos.mpr hc.slack).le
  have hu := div_lt_div_of_pos_left hk' hrate hc.price
  obtain ⟨y,hy,h⟩ := exists_between hu
  have hx := div_pos hk' he
  have hv := mul_pos hrate (hx.trans hy)
  rw [lt_div_iff₀ hrate] at h
  obtain ⟨α,hα,hα'⟩ := exists_between (show t.rate*(t.θ+η)*y/k < 1 from
    (div_lt_one hk').mpr (by linarith))
  have ha := (div_pos hv hk').trans hα
  rw [div_lt_iff₀ hk'] at hα
  refine ⟨(α+1)/2,by positivity,by linarith,fun δ hδ =>
    dial hk hc hP hx hy ?_ (by linarith : t.rate*(t.θ+η)*y < k*α) hα' hδ⟩
  rw [mul_div_cancel₀ _ he.ne']

end
end Typical.Boxes
