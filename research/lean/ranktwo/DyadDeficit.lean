import DyadBracket

/-!
# The normalized logarithm at all cost scales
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

def deficit (T t : ℝ) (strict : Bool) := log (exp (t*T)*worst 2 T t strict) / T

theorem deficit_bounds (hz : 0 < z) (hz' : z ≤ 1/16) (ht : (10000/z^2)^4 ≤ t)
    (hx : 0 ≤ x) (hu : x < 1) (m : ℕ) (hT : 0 < m+x) (strict : Bool) :
    m/(m+x)*log (2-exp (-t)) ≤ deficit (m+x) t strict ∧
    deficit (m+x) t strict ≤ log 2+4*z := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have ha : 0 < 2-exp (-t) := by linarith [exp_lt_one_iff.mpr (neg_neg_of_pos ht0)]
  obtain ⟨hl,hr⟩ := bracket_rank_two hz hz' ht hx hu m strict
  have hb := pow_pos ha m
  have hc := log_le_log hb hl
  have hd := log_le_log (hb.trans_le hl) hr
  rw [log_pow] at hc
  rw [log_exp] at hd
  unfold deficit
  rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right hT,div_le_iff₀ hT]
  exact ⟨hc,hd⟩

theorem eventual_upper (ha : log 2 < a) :
    ∀ᶠ t : ℝ in Filter.atTop, ∀ T, 0 < T → ∀ strict, deficit T t strict < a := by
  let z := min ((a-log 2)/8) (1/16)
  have hz : 0 < z := lt_min (by linarith) (by norm_num)
  have hh : z ≤ 1/16 := min_le_right _ _
  have hg : log 2 + 4*z < a := by linarith [show z ≤ (a-log 2)/8 from min_le_left _ _]
  filter_upwards [Filter.eventually_ge_atTop ((10000/z^2)^4)] with t ht
  intro T hT strict
  let m := ⌊T⌋₊
  let x := T-m
  have hx : 0 ≤ x := sub_nonneg.mpr (Nat.floor_le hT.le)
  have hu : x < 1 := by unfold x m; linarith [Nat.lt_floor_add_one T]
  have he : m+x=T := by unfold x; ring
  have hb := (deficit_bounds hz hh ht hx hu m (he.symm ▸ hT) strict).2
  rw [he] at hb
  exact hb.trans_lt hg

theorem log_base :
    Filter.Tendsto (fun t => log (2-exp (-t))) Filter.atTop (nhds (log 2)) := by
  simpa only [sub_zero] using
    (tendsto_exp_neg_atTop_nhds_zero.const_sub 2).log (by norm_num)

end
end Flagship.Containers.Routing.Precision.Dyad
