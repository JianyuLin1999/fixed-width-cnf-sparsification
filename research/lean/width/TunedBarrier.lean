import TunedWindow

/-!
# An obstruction even at rates of order one over k to the k
-/
namespace Flagship.Tuned
open Finset Filter Rate
open scoped Classical Topology
noncomputable section
variable {d k n m : ℕ}

variable {ε C D : ℝ}


theorem coefficient_le : coefficient ≤ 1 := by
  unfold coefficient factor
  norm_num

theorem absorb (hk : 0 < k) (h : 1 ≤ Real.log k) :
    (coefficient*k*Real.log k/4)^k ≤ (coefficient*k*Real.log k)^(k-1) := by
  have hh := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < k)
  have ht : coefficient*k*Real.log k ≤ 4^k := by
    have hk' : (k:ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n:=k)).le
    rw [show (4:ℝ)=2*2 by norm_num,mul_pow]
    have hl : 0 ≤ Real.log k := by linarith
    exact mul_le_mul ((mul_le_of_le_one_left (by positivity) coefficient_le).trans hk')
      ((by linarith : Real.log k ≤ k).trans hk') hl (by positivity)
  rw [div_pow,div_le_iff₀ (by positivity)]
  have hx := coefficient_pos
  have hy : 0 ≤ Real.log k := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤
    (coefficient*k*Real.log k)^(k-1)))
  rw [← pow_succ,Nat.sub_add_cancel hk]

theorem root_compare {x B : ℝ} (hk : 0 < k) (hc : 0 ≤ C) (hx : 0 < x)
    (h : C*x ≤ B) (hb : B^k ≤ D^(k-1)) :
    (C / inversePower k x)^k ≤ (D / inversePower k x)^(k-1) := by
  simp only [inversePower,one_div,div_inv_eq_mul,mul_pow]
  have h₁ := (pow_le_pow_left₀ (mul_nonneg hc hx.le) h k).trans hb
  rw [mul_pow] at h₁
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (x^k)^(k-1)))
  rw [mul_assoc,← pow_succ',Nat.sub_add_cancel hk]

theorem base_price {x : ℝ} (hk : 10041 ≤ k) (hlog : 1 ≤ Real.log k)
    (hx : k ≤ x) (hc : 0 ≤ C) (h : Fits k (inversePower k x) C) :
    coefficient*k*Real.log k/4 < C*x := by
  have hp : 0 < k := by omega
  have hx' := lt_of_lt_of_le (by positivity : (0:ℝ)<k) hx
  have he : 0 < inversePower k x := by unfold inversePower;positivity
  have hl := inverse_log hp hx
  have h₁ : (k:ℝ) ≤ logarithm (inversePower k x) :=
    (le_mul_of_one_le_right (by positivity) hlog).trans hl
  have h₂ := h.obligation (by omega) hc he (inverse_small hk hx)
  rw [full_cost h₁ hp] at h₂
  by_contra! h₃
  refine h₂.not_ge ((root_compare hp hc hx' h₃ (absorb hp hlog)).trans ?_)
  have := coefficient_pos
  have h₄ : 0 ≤ Real.log k := by linarith
  apply pow_le_pow_left₀ (by positivity)
  apply div_le_div_of_nonneg_right _ he.le
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hl coefficient_pos.le

theorem necessary {η : ℕ → ℝ} (h : Window η) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, η k < inversePower k (c*k*Real.log k) := by
  obtain ⟨C,hC,hh⟩ := h
  let c := coefficient/(4*(C+1))
  have hc : 0 < c := by have := coefficient_pos;unfold c;positivity
  refine ⟨c,hc,?_⟩
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hh,eventually_ge_atTop 10041,ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop (1/c)] with k hk hk' hl h'
  change 1 ≤ Real.log k at hl
  change 1/c ≤ Real.log k at h'
  have h₁ : (k:ℝ) ≤ c*k*Real.log k := by
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp h') (Nat.cast_nonneg (α:=ℝ) k)]
  have hx : 0 < c*k*Real.log k := lt_of_lt_of_le
    (Nat.cast_pos.mpr (show 0 < k by omega)) h₁
  by_contra! he
  have h₂ := base_price hk' hl h₁ hC (hk _ (by unfold inversePower;positivity) he)
  have h₃ : (C+1)*(c*k*Real.log k) = coefficient*k*Real.log k/4 := by
    unfold c
    field_simp
  linarith only [hx,h₂,h₃]

end
end Flagship.Tuned
