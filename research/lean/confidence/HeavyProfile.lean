import HeavyWindow

/-!
# The critical window with a varying fractional budget

The crossover at budgets of order `1 / log r` follows from the finite
uniform estimate, with no interchange of a limit and a supremum.
-/
namespace Flagship.Containers.Routing.Precision.Heavy
open Finset Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
open scoped FinsetFamily
open Spectrum
variable {T x : ℝ} {d : ℕ}

open Filter Topology

theorem critical_time (c : ℝ) : Tendsto (fun r : ℕ => log r+c) atTop atTop := by
  have h : Tendsto (fun r : ℕ => log r) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply tendsto_atTop.2
  intro b
  filter_upwards [h.eventually (eventually_ge_atTop (b-c))] with r hr
  exact sub_le_iff_le_add.mp hr

theorem window_profile (c : ℝ) (D J : ℕ → ℕ) (P : ℕ → ℝ)
    (hD : ∀ᶠ r in atTop, 1 ≤ D r ∧ D r ≤ r ∧ 12 ≤ J r ∧ D r ≤ 2^(J r))
    (hJ : Tendsto (fun r : ℕ => log r+c-4*delay (J r)) atTop atTop)
    (hP : ∀ᶠ r in atTop, 0 < P r ∧ P r ≤ 1)
    (hx : Tendsto (fun r : ℕ => exp (-((log r+c)*P r))) atTop (𝓝 x)) :
    Tendsto (fun r : ℕ => sSup (lightValues r (D r) (log r+c) (P r))) atTop
      (𝓝 (1-exp (-exp (-c))*(1-x))) := by
  let f (r : ℕ) := log r + c
  have ht : Tendsto f atTop atTop := critical_time c
  have h₁ : Tendsto (fun r => 1-exp (-(f r))) atTop (𝓝 1) := by
    simpa only [Function.comp_def,sub_zero] using
      (tendsto_const_nhds (x:=(1:ℝ))).sub (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht)
  have h₂ : Tendsto (fun r => (1-exp (-(f r)))^r) atTop (𝓝 (exp (-exp (-c)))) := by
    simpa only [miss,sub_sub_cancel,f] using
      (tendsto_const_nhds (x:=(1:ℝ))).sub (critical_miss c)
  have h₃ : Tendsto (fun r => (1-exp (-(f r)))^(r-1)) atTop (𝓝 (exp (-exp (-c)))) := by
    have hh := h₂.div h₁ one_ne_zero
    rw [div_one] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_ge_atTop 1,ht.eventually (eventually_gt_atTop 0)] with r hr h
    have hp : 0 < 1-exp (-(f r)) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr h))
    rw [Pi.div_apply,div_eq_iff hp.ne',←pow_succ,Nat.sub_add_cancel hr]
  let g (r : ℕ) := 1 - (1-exp (-(f r)))^(r-1)*(1-exp (-(f r*P r)))
  have hg : Tendsto g atTop (𝓝 (1-exp (-exp (-c))*(1-x))) :=
    tendsto_const_nhds.sub (h₃.mul (tendsto_const_nhds.sub hx))
  let e (r : ℕ) := exp (4*delay (J r)-f r)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e,f,Function.comp_def,neg_sub] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hJ
  have hb : ∀ᶠ r in atTop, g r ≤ sSup (lightValues r (D r) (f r) (P r)) ∧
      sSup (lightValues r (D r) (f r) (P r)) ≤ g r + e r := by
    filter_upwards [hD,hP,ht.eventually (eventually_gt_atTop 0)] with r hd hp h
    have hh := window_error h hp.1 hp.2 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2
    exact ⟨sub_nonneg.mp hh.1,sub_le_iff_le_add'.mp hh.2⟩
  have hu := hg.add he
  rw [add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hg hu
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

theorem fixed_profile (c : ℝ) (hd : 1 ≤ d) (P : ℕ → ℝ)
    (hP : ∀ᶠ r in atTop, 0 < P r ∧ P r ≤ 1)
    (hx : Tendsto (fun r : ℕ => exp (-((log r+c)*P r))) atTop (𝓝 x)) :
    Tendsto (fun r : ℕ => sSup (lightValues r d (log r+c) (P r))) atTop
      (𝓝 (1-exp (-exp (-c))*(1-x))) := by
  apply window_profile c (fun _ => d) (fun _ => d+12) P _ _ hP hx
  · filter_upwards [eventually_ge_atTop d] with r hr
    exact ⟨hd,hr,by omega,le_trans (Nat.le_add_right d 12) Nat.lt_two_pow_self.le⟩
  · simpa only [sub_eq_add_neg,add_assoc] using critical_time (c-4*delay (d+12))

theorem fixed_critical (c : ℝ) (hd : 1 ≤ d) (hT : 0 < T) (hu : T ≤ 1) :
    Tendsto (fun r : ℕ => sSup (lightValues r d (log r+c) T)) atTop
      (𝓝 (1-exp (-exp (-c)))) := by
  have hx := Real.tendsto_exp_neg_atTop_nhds_zero.comp ((critical_time c).atTop_mul_const hT)
  simpa only [sub_zero,mul_one] using fixed_profile c hd (fun _ => T)
    (Eventually.of_forall (fun _ => ⟨hT,hu⟩)) hx

theorem fixed_scale (c : ℝ) (hd : 1 ≤ d) (hx : 0 < x) :
    Tendsto (fun r : ℕ => sSup (lightValues r d (log r+c) (x/(log r+c)))) atTop
      (𝓝 (1-exp (-exp (-c))*(1-exp (-x)))) := by
  have he := (critical_time c).eventually (eventually_ge_atTop x)
  apply fixed_profile c hd
  · filter_upwards [he] with r hr
    exact ⟨div_pos hx (hx.trans_le hr), (div_le_one (hx.trans_le hr)).mpr hr⟩
  refine (tendsto_const_nhds (x:=exp (-x))).congr' ?_
  filter_upwards [he] with r hr
  rw [mul_div_cancel₀ _ (hx.trans_le hr).ne']

end
end Flagship.Containers.Routing.Precision.Heavy
