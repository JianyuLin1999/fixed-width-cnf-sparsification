import QuotaPremium

/-!
# Higher levels under the original Bernoulli law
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

theorem strength_le (hL : 1 ≤ L) (hp : 0 < p) (hq : 0 < q) :
    strength p q L ≤ p/q := by
  rw [strength]
  exact mul_le_of_le_one_left (by positivity)
    (sub_le_self _ (by have : 0 < L := (by linarith);positivity))

theorem subset_later (hq : 0 ≤ q) (hj : h ≤ j) (n : ℕ) :
    upper q n j ≤ upper q n h := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => layer_nn hq _ _)
  exact fun _ he => mem_Ico.mpr ⟨hj.trans (mem_Ico.mp he).1,(mem_Ico.mp he).2⟩

omit [DecidableEq V] in
theorem common (hL : 1 ≤ L) (hp : 0 < p) (hu : p ≤ 1) (hq : 0 < q)
    (hj : cutAt L q W.card ≤ j) (hm : 3*(j:ℝ) ≤ p*W.card) :
    miss W p (j+1) ≤ Real.exp (-(strength p q L*upper q W.card (j+1))) := by
  have hl : 0 < L := by linarith
  have h₁ : (j:ℝ)*Real.log 4 ≤ 7/15*(p*W.card) := by
    have hx : Real.log 4 ≤ 7/5 := by
      rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
      norm_num;linarith [Real.log_two_lt_d9]
    linarith [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) j)]
  have h₂ := (subset_later hq.le (Nat.succ_le_succ hj) W.card).trans (large_price hL hq W.card)
  change upper q W.card (j+1) ≤ _ at h₂
  have h₃ : strength p q L*upper q W.card (j+1) ≤ p*W.card/16 := by
    apply le_trans (mul_le_mul_of_nonneg_left h₂ (strength_pos hL hp hq).le)
    apply le_trans (mul_le_mul_of_nonneg_right (strength_le hL hp hq) (by positivity))
    field_simp
    nlinarith [(Nat.cast_nonneg (α:=ℝ) W.card)]
  apply le_trans (markov hp.le (show 1 ≤ (4:ℝ) by norm_num) j W)
  exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right (gentle hp.le hu) (Nat.cast_nonneg (α:=ℝ) W.card),show 0 ≤ p*W.card by positivity])

theorem rare_level (hp : 0 < p) (hq : 0 < q) (hT : 1024*q ≤ p)
    (hm : p*n ≤ 3*(j:ℝ)) :
    p/q*upper q n (j+1) ≤ layer p n (j+1) / Real.exp (p*n) := by
  have hu : Real.exp 4 ≤ p/q := by
    rw [show (4:ℝ)=(4:ℕ)*(1:ℝ) by norm_num,Real.exp_nat_mul]
    apply le_trans (pow_le_pow_left₀ (Real.exp_pos _).le
      (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3) 4)
    rw [le_div_iff₀ hq];linarith
  have hh : Real.exp (q*n) * Real.exp (p*n) ≤ (p/q)^j := by
    rw [←Real.exp_add]
    apply le_trans _ (pow_le_pow_left₀ (Real.exp_pos _).le hu j)
    rw [←Real.exp_nat_mul,Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hT (Nat.cast_nonneg (α:=ℝ) n)]
  apply le_trans (mul_le_mul_of_nonneg_left (above hq.le n (j+1)) (by positivity))
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = (p/q*layer q n (j+1)) * (Real.exp (q*n) * Real.exp (p*n)) := by ring
    _ ≤ (p/q*layer q n (j+1)) * (p/q)^j :=
      mul_le_mul_of_nonneg_left hh (mul_nonneg (by positivity) (layer_nn hq.le ..))
    _ = _ := by rw [layer,layer,pow_succ,pow_succ,div_pow];field_simp

end
end Flagship.Containers.Routing.Profile
