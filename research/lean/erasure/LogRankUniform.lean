import LogRankNecessary

/-!
# Sufficiency at every price along a growing sequence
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

open Filter Topology Precision Precision.Spectrum
variable {R : ℕ → ℕ} {T : ℕ → ℝ}

def UniformRate (R : ℕ → ℕ) (T : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x : ℝ, 0 < x → ∀ strict : Bool,
    exp (-(T i*x)) ≤ worst (R i) x (T i) strict ∧
    worst (R i) x (T i) strict ≤ exp (-((1-ε)*T i*x))

theorem small_scale (hr : ∀ i, 1 ≤ R i) (ht : Tendsto T atTop atTop)
    (hl : Tendsto (fun i => log (R i)/T i) atTop (𝓝 0)) :
    Tendsto (fun i => scale (R i)/T i) atTop (𝓝 0) := by
  have h₁ := (ht.const_div_atTop (scale 1)).add (hl.const_mul (2^(60:ℕ)))
  rw [mul_zero,zero_add] at h₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁ ?_ ?_
  · filter_upwards [ht.eventually_gt_atTop 0] with i hi
    exact (div_pos (scale_pos _) hi).le
  filter_upwards [ht.eventually_gt_atTop 0] with i hi
  change scale (R i)/T i ≤ scale 1/T i+2^(60:ℕ)*(log (R i)/T i)
  rw [←mul_div_assoc,←add_div]
  apply div_le_div_of_nonneg_right _ hi.le
  have h₂ := hr i
  by_cases h : R i = 1
  · simp [h]
  exact (scale_le_log (r:=R i) (by omega)).trans (le_add_of_nonneg_left (scale_pos 1).le)

theorem suffices_log (hr : ∀ i, 1 ≤ R i) (ht : Tendsto T atTop atTop)
    (hl : Tendsto (fun i => log (R i)/T i) atTop (𝓝 0)) :
    UniformRate R T := by
  have hs := small_scale hr ht hl
  have hh := (hs.rpow_const (p:=(5:ℝ)/12) (Or.inr (by norm_num))).const_mul 5
  rw [zero_rpow (by norm_num),mul_zero] at hh
  intro ε he
  filter_upwards [ht.eventually_gt_atTop 0,hs.eventually_lt_const one_pos,
    hh.eventually_lt_const he] with i hi hc hd
  intro x hx strict
  have hl : scale (R i) ≤ T i := (div_lt_one hi).mp hc |>.le
  refine ⟨advantage (hr i) hi hx strict,(spectrum (hr i) twelfths hl hx strict).trans
    (exp_le_exp.mpr (neg_le_neg ?_))⟩
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hi.le) hx.le
  refine le_trans ?_ (le_max_right _ _)
  change 5*(scale (R i)/T i)^((5:ℝ)/12) < ε at hd
  unfold error
  linarith only [hd, sqrt_nonneg (scale (R i)/T i)]

end
end Flagship.Containers.Routing.Erasure
