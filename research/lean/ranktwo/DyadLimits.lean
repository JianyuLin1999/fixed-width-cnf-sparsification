import DyadDeficit

/-!
# Sharp logarithmic asymptotics with no rate constraint on the cost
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

open Filter

theorem integer_law (m : ℝ → ℕ) (hm : ∀ t, 0 < m t) (strict : ℝ → Bool) :
    Tendsto (fun t => deficit (m t) t (strict t)) atTop (nhds (log 2)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [log_base.eventually_const_lt ha,
      eventually_ge_atTop ((10000/(1/16:ℝ)^2)^4)] with t hl ht
    have hp : 0 < (m t : ℝ) := by exact_mod_cast hm t
    have hx := (deficit_bounds (by norm_num : (0:ℝ) < 1/16) le_rfl ht le_rfl
      zero_lt_one (m t) (by simpa using hp) (strict t)).1
    rw [add_zero,div_self hp.ne',one_mul] at hx
    exact hl.trans_le hx
  intro a ha
  filter_upwards [eventual_upper ha] with t ht
  exact ht (m t) (by exact_mod_cast hm t) (strict t)

theorem growing_law (T : ℝ → ℝ) (hT : Tendsto T atTop atTop) (strict : ℝ → Bool) :
    Tendsto (fun t => deficit (T t) t (strict t)) atTop (nhds (log 2)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    have h : Tendsto (fun t => (1-1/T t)*log (2-exp (-t))) atTop (nhds (log 2)) := by
      simpa only [sub_zero,one_mul] using ((hT.const_div_atTop 1).const_sub 1).mul log_base
    filter_upwards [h.eventually_const_lt ha,hT.eventually (eventually_gt_atTop 0),
      log_base.eventually_const_lt (by linarith [log_two_gt_d9] : 0 < log 2),
      eventually_ge_atTop ((10000/(1/16:ℝ)^2)^4)] with t hl hp hb ht
    change 0 < T t at hp
    let m := ⌊T t⌋₊
    let x := T t - m
    have hx : 0 ≤ x := sub_nonneg.mpr (Nat.floor_le hp.le)
    have hu : x < 1 := by unfold x m; linarith [Nat.lt_floor_add_one (T t)]
    have he : m+x=T t := by unfold x; ring
    have hd := (deficit_bounds (by norm_num : (0:ℝ) < 1/16) le_rfl ht hx hu m
      (he.symm ▸ hp) (strict t)).1
    rw [he] at hd
    refine hl.trans_le ((mul_le_mul_of_nonneg_right ?_ hb.le).trans hd)
    rw [le_div_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne']
    linarith
  intro a ha
  filter_upwards [eventual_upper ha,hT.eventually (eventually_gt_atTop 0)] with t ht hp
  exact ht (T t) hp (strict t)

theorem fixed_integer (hm : 0 < m) (strict : Bool) :
    Tendsto (fun t => exp (t*m) * worst 2 m t strict) atTop (nhds ((2:ℝ)^m)) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have h := (integer_law (fun _ => m) (fun _ => hm) (fun _ => strict)).const_mul (m:ℝ)
  have he := continuous_exp.continuousAt.tendsto.comp h
  rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2)] at he
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop ((10000/(1/16:ℝ)^2)^4)] with t ht
  have ht' : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hz : 0 < 2-exp (-t) := by linarith [exp_lt_one_iff.mpr (neg_neg_of_pos ht')]
  have hb := (bracket_rank_two (by norm_num : (0:ℝ) < 1/16) le_rfl ht
    le_rfl zero_lt_one m strict).1
  rw [add_zero] at hb
  change exp (m * deficit m t strict) = _
  rw [deficit,mul_div_cancel₀ _ hp.ne',exp_log ((pow_pos hz m).trans_le hb)]

end
end Flagship.Containers.Routing.Precision.Dyad
