import Overlap
import LowerScale

/-!
# The secant condition for moments

We use the polynomial form of a divided difference. This also covers
the zero prefix and avoids division by the length of a new extension.
-/
namespace Typical.Moments
open Finset Filter Induced Extensions
open scoped Classical Topology
noncomputable section
variable {n k i u t : ℕ} {x y β γ r : ℝ}

theorem power_step (m : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (m:ℝ)*x^(m-1) + x^m ≤ (x+1)^m := by
  have hh (l) (hl : l ∈ range m) : x^(m-1) ≤ (x+1)^l*x^(m-1-l) := by
    have he : l + (m-1-l) = m-1 := by have := mem_range.mp hl; omega
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hx (show x ≤ x+1 by linarith) l) (show 0 ≤ x^(m-1-l) by positivity))
    rw [← pow_add,he]
  have hs := sum_le_sum hh
  rw [sum_const,card_range,nsmul_eq_mul] at hs
  have he := geom_sum₂_mul (x+1) x m
  rw [add_sub_cancel_left,mul_one] at he
  linarith

theorem choose_difference (hk : 0 < k) (i u : ℕ) :
    (k.factorial:ℝ)*((i+u).choose k - i.choose k:ℝ) ≤
    ((i+u:ℕ):ℝ)^k - (i:ℝ)^k := by
  induction u with
  | zero => simp
  | succ u ih =>
    let y := i+u
    have hf : k.factorial = k*(k-1).factorial := by
      simpa [Nat.sub_add_cancel hk] using Nat.factorial_succ (k-1)
    have hh : ((k-1).factorial:ℝ)*y.choose (k-1) ≤ (y:ℝ)^(k-1) := by
      exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose y (k-1)).symm.le.trans
        (Nat.descFactorial_le_pow y (k-1))
    have hs : (k.factorial:ℝ)*y.choose (k-1) ≤ (k:ℝ)*y^(k-1) := by
      rw [hf,Nat.cast_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left hh (by positivity)
    have hl := power_step k (y:ℝ) (Nat.cast_nonneg _)
    rw [← Nat.add_assoc,Nat.choose_succ_left _ _ hk,Nat.cast_add,Nat.cast_add,Nat.cast_one]
    change (k.factorial:ℝ) * ((y.choose (k-1):ℝ)+y.choose k - i.choose k) ≤
      ((y:ℝ)+1)^k-(i:ℝ)^k
    linarith

def divided (k : ℕ) (β γ : ℝ) : ℝ :=
  ∑ l ∈ range k, γ^l * β^(k-1-l)

theorem divided_mono (k : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h₁ : x ≤ β*r) (h₂ : y ≤ γ*r) :
    divided k x y ≤ divided k β γ * r^(k-1) := by
  unfold divided
  rw [sum_mul]
  refine sum_le_sum fun l hl => ?_
  have he : l + (k-1-l) = k-1 := by have := mem_range.mp hl; omega
  apply (mul_le_mul (pow_le_pow_left₀ hy h₂ _) (pow_le_pow_left₀ hx h₁ _)
    (by positivity) (pow_nonneg (hy.trans h₂) _)).trans_eq
  rw [mul_pow,mul_pow,mul_mul_mul_comm,← pow_add,he]

theorem secant_raw (hk : 0 < k) (u : ℕ)
    (hi : (i:ℝ) ≤ β*r) (hj : ((i+u:ℕ):ℝ) ≤ γ*r) :
    (k.factorial:ℝ)*(((i+u).choose k - i.choose k:ℕ):ℝ) ≤
      divided k β γ * r^(k-1) * u := by
  rw [Nat.cast_sub (Nat.choose_le_choose _ (by omega))]
  apply (choose_difference hk i u).trans
  rw [← geom_sum₂_mul,show ((i+u:ℕ):ℝ)-(i:ℝ) = u by push_cast; ring]
  exact mul_le_mul_of_nonneg_right (divided_mono k (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hi hj) (by positivity)

theorem at_one (hk : 2 ≤ k) (hβ : 0 ≤ β) (hb : β < 1) :
    divided k β 1 < k := by
  have h : (k:ℝ) = ∑ _l ∈ range k, (1:ℝ) := by simp
  rw [h]
  refine sum_lt_sum (fun l _ => ?_) ⟨0,mem_range.mpr (by omega),?_⟩
  · rw [one_pow,one_mul]
    exact pow_le_one₀ hβ hb.le
  · rw [one_pow,one_mul,Nat.sub_zero]
    exact (pow_le_of_le_one hβ hb.le (by omega)).trans_lt hb

theorem divided_zero (hk : 0 < k) (hγ : 0 < γ) : divided k 0 γ = γ^(k-1) := by
  have h := hk.ne'
  apply mul_right_cancel₀ hγ.ne'
  have he := geom_sum₂_mul γ 0 k
  rw [sub_zero,zero_pow h,sub_zero] at he
  rw [divided,he,← pow_succ,Nat.sub_add_cancel (by omega)]

theorem choose_upper (hk : 2 ≤ k) (hβ : 0 ≤ β) (hb : β < 1) :
    ∃ γ : ℝ, 1 < γ ∧ γ < 2 ∧ divided k β γ < k := by
  have hc : Continuous (fun y : ℝ => divided k β y) := by unfold divided; fun_prop
  have hh : ∀ᶠ γ in 𝓝[>] (1:ℝ), divided k β γ < k :=
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const (at_one hk hβ hb)
  have hp : ∀ᶠ γ in 𝓝[>] (1:ℝ), 1 < γ := self_mem_nhdsWithin
  exact (hp.and (((eventually_lt_nhds (by norm_num : (1:ℝ)<2)).filter_mono
    nhdsWithin_le_nhds).and hh)).exists

end
end Typical.Moments
