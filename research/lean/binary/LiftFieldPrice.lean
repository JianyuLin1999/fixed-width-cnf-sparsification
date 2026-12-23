import LiftDirections
import LargeAlphabet

/-!
# Small witness charges and the total incidence loss of a folded block
-/
namespace Flagship.Folded
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w l N M R C : ℕ}
variable {q B δ α ε ρ x : ℝ}
open Binary

def fieldBit (l : ℕ) : ℝ := Real.exp (1/(l:ℝ)^7)

theorem field_pattern (K : ℕ) :
    ∀ᶠ l : ℕ in atTop, 2*(((l^19)^(K+1):ℕ):ℝ) ≤ fieldBit l^(l^8) := by
  have ha := (slow (19*(K+1)) (by norm_num : (0:ℝ) < 1)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))
  filter_upwards [ha,eventually_gt_atTop 0] with l ha hl
  rw [pow_mul,neg_one_mul,Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (by positivity)] at ha
  rw [fieldBit,← Real.exp_nat_mul]
  push_cast
  rw [show (l:ℝ)^8*(1/l^7) = l by field_simp]
  linarith only [ha]

theorem field_bit (hk : 10 ≤ K) (hp : 4 ≤ p) (hlo : l^7 ≤ p)
    (hl : 0 < l) (hh : h ≤ p^(K+1)) :
    loss p K*(4*h:ℝ) < 1/2 ∧ 1 < (1-loss p K*(4*h:ℝ))*fieldBit l := by
  have hp' : 0 < p := by omega
  have h₀ : 4 ≤ (p:ℝ) := by exact_mod_cast hp
  have hq : 0 ≤ loss p K := by unfold loss price; positivity
  have h₁ := loss_identity hk hp'
  have h₂ : loss p K*(4*h:ℝ) ≤ 4/(p:ℝ)^5 := by
    have ha : (h:ℝ) ≤ (p:ℝ)^K*p := by rw [← pow_succ]; exact_mod_cast hh
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 4)) hq)
    rw [le_div_iff₀ (by positivity)]
    linarith only [h₁]
  have h₃ : (p:ℝ)^3 ≤ (p:ℝ)^5 := pow_le_pow_right₀ (by linarith) (by decide)
  have h₄ : 4/(p:ℝ)^5 < 1/2 := by
    field_simp
    nlinarith [pow_le_pow_left₀ (by norm_num) h₀ 3]
  have h₅ : 1/(p:ℝ)+1 ≤ fieldBit l := by
    apply le_trans _ (Real.add_one_le_exp _)
    gcongr
    exact_mod_cast hlo
  refine ⟨h₂.trans_lt h₄,lt_of_lt_of_le ?_ (mul_le_mul (sub_le_sub_left h₂ _) h₅
    (by positivity) (by linarith only [h₂,h₄]))⟩
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left (show 16 ≤ (p:ℝ)^2 by nlinarith)
    (Nat.cast_nonneg (α := ℝ) p)]

theorem field_slack (hl : 0 < l) (hd : 0 < δ) (hL : (24*(K:ℝ)+10)/δ ≤ l)
    (hn : 2*(d:ℝ) ≤ δ*h) :
    2*((2*(↑(3*K:ℕ):ℝ)+2)*(1/↑(l^9:ℕ)*h)) + d +
      ↑(l^8:ℕ)*(1/↑(l^9:ℕ)*h) ≤ δ*h := by
  have h₁ : 1/(l:ℝ)^9 ≤ 1/l := one_div_le_one_div_of_le (by positivity)
    (by simpa using pow_le_pow_right₀ (show 1 ≤ (l:ℝ) by exact_mod_cast hl) (by decide : 1 ≤ 9))
  have h₂ : (24*(K:ℝ)+10)/l ≤ δ := (div_le_iff₀ (by positivity)).mpr
    (by linarith only [(div_le_iff₀ hd).mp hL])
  have h₃ : (l:ℝ)^8*(1/(l:ℝ)^9*h) = (1/l)*(h:ℝ) := by field_simp
  push_cast
  rw [h₃]
  have ha := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) h)
  have hb := mul_le_mul_of_nonneg_left h₁
    (by positivity : 0 ≤ (24*(K:ℝ)+8)*h)
  simp only [div_eq_mul_inv] at ha hb ⊢
  linarith only [ha,hb,hn]

end
end Flagship.Folded
