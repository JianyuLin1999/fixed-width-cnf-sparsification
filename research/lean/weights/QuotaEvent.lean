import QuotaCut

/-!
# Upper and lower tail tests for a block count
-/
namespace Flagship.Containers.Routing.Profile
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {labels : Finset J} {Outer : Graph J} {cost : J → ℝ} {source : Finset V → Finset J}
variable {keys : Finset I} {pool : I → Finset V} {tags : I → Finset J}
variable {emit : I → Finset V → Finset J} {o e₀ : I} {σ : J → I} {ρ : J → Graph V}
variable {area : J → Finset V} {C : Graph J}

def miss (W : Finset V) (p : ℝ) (j : ℕ) :=
  law W p (fun X => if X.card < j then 1 else 0)

theorem gentle (hp : 0 ≤ p) (hu : p ≤ 1) : odds p ≤ 7*p/4 := by
  have h := convexOn_exp.2 (Set.mem_univ (1:ℝ)) (Set.mem_univ (0:ℝ)) hp
    (sub_nonneg.mpr hu) (by ring : p+(1-p)=1)
  simp only [smul_eq_mul,mul_one,mul_zero,add_zero,Real.exp_zero] at h
  unfold odds
  nlinarith [Real.exp_one_lt_d9]

omit [DecidableEq V] in
theorem markov (hp : 0 ≤ p) (hy : 1 ≤ y) (j : ℕ) (W : Finset V) :
    miss W p (j+1) ≤
      Real.exp (j*Real.log y + W.card*(odds p/y)-p*W.card) := by
  have hy' : 0 < y := by linarith
  have ho := odds_nonneg hp
  rw [miss,law,op,←Real.exp_nat_mul,mul_comm (W.card:ℝ) p,div_le_iff₀ (by positivity),
    ←Real.exp_add,sub_add_cancel,Real.exp_add,Real.exp_nat_mul,Real.exp_log hy']
  calc
    _ ≤ ∑ X ∈ W.powerset, y^j*(odds p/y)^X.card := by
      apply sum_le_sum
      intro X _
      split
      next h =>
        rw [mul_one,div_pow,←mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hy (by omega)) (by positivity)
      · rw [mul_zero];positivity
    _ ≤ _ := by
      rw [←mul_sum,cube_eval,Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by linarith [Real.add_one_le_exp (odds p/y)]) _) (by positivity)

omit [DecidableEq V] in
theorem mass (hp : 0 ≤ p) (W : Finset V) (j : ℕ) :
    miss W p j + layer p W.card j / Real.exp (p*W.card) ≤ 1 := by
  have ho : p ≤ odds p := by rw [odds];linarith [Real.add_one_le_exp p]
  let f (X : Finset V) := if X.card = j then (1:ℝ) else 0
  have he : op W (odds p) f = layer (odds p) W.card j := by
    have hh : W.powerset.filter (fun X => X.card = j) = powersetCard j W := by ext;simp
    simp only [op,f,mul_ite,mul_one,mul_zero,←sum_filter,hh,layer]
    rw [←card_powersetCard,←nsmul_eq_mul,←sum_const]
    exact sum_congr rfl fun X hx => by rw [(mem_powersetCard.mp hx).2]
  have hh : miss W p j + law W p f ≤ 1 := by
    rw [←law_const W p 1,miss,law,law,law,←add_div,op,op,op,←sum_add_distrib]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro X _
    rw [←mul_add]
    apply mul_le_mul_of_nonneg_left _ (by have := odds_nonneg hp;positivity)
    unfold f;split_ifs <;> norm_num
    omega
  rw [law,he,←Real.exp_nat_mul,mul_comm (W.card:ℝ) p] at hh
  apply le_trans _ hh
  unfold layer;gcongr

end
end Flagship.Containers.Routing.Profile
