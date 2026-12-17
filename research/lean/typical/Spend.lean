import Reservoir

/-!
# Comparing the total permitted loss with a residual clique population
-/
namespace Typical.FirstWindow
open Finset Extensions Signal Induced Blocks Packing Profile Filter Links Face
open scoped Classical Topology
noncomputable section
variable {n : ℕ} {a b γ c : ℝ}

def leak (γ : ℝ) (n : ℕ) :=
  (1+2*(n:ℝ))*fee 0 γ (2*Real.log 2) n

theorem unit (γ a : ℝ) (n : ℕ) :
    fee 0 γ a n = price a (scale 2 n) * ideal n 2 0 (sizeAt 2 γ n) := by
  simp [fee,Links.length]

theorem cheaper (γ : ℝ) (hn : 0 < n) (hr : 0 ≤ scale 2 n)
    (h : a ≤ b) : fee 0 γ b n ≤ fee 0 γ a n := by
  rw [unit,unit]
  apply mul_le_mul_of_nonneg_right _ (ideal_pos hn _ _ _).le
  rw [price,price,Real.exp_le_exp]
  exact neg_le_neg (mul_le_mul_of_nonneg_right h hr)

theorem linear_shift (γ a : ℝ) (hn : 0 < n) :
    fee 0 γ (a-Real.log 2) n = n * fee 0 γ a n := by
  rw [unit,unit,← mul_assoc]
  congr 1
  rw [price,price,show -((a-Real.log 2)*scale 2 n) =
    Real.log 2*scale 2 n + -(a*scale 2 n) by ring,Real.exp_add,
    graph_log hn,Real.exp_log (by positivity)]

theorem affordable (γ : ℝ) (K : ℕ) (ha : Real.log 2 + c < a)
    (hb : a-Real.log 2 < b) (hb' : b < Real.log 2) :
    ∀ᶠ n in atTop, leak γ n + (n * fee 0 γ a n + K*fee 0 γ b n) <
      fee 0 γ c n / 16 := by
  have hh : 0 < a-Real.log 2-c := by linarith
  filter_upwards [margin (le_refl 2) hh (16*((K:ℝ)+4)+1) 0,
    (scale_top (le_refl 2)).eventually_ge_atTop 0,eventually_gt_atTop (0:ℕ)] with n he hr hn
  rw [pow_zero,mul_one] at he
  have ha' := cheaper γ hn hr (show a ≤ 2*Real.log 2 by linarith)
  have hb₀ := cheaper γ hn hr hb.le
  rw [linear_shift γ _ hn] at hb₀
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp := fee_pos 0 γ a hn
  have hu : leak γ n ≤ 3*n*fee 0 γ a n :=
    mul_le_mul (by linarith) ha' (fee_pos _ _ _ hn).le (by positivity)
  calc
    _ ≤ ((K:ℝ)+4)*(n*fee 0 γ a n) := by
      linarith only [hu,mul_le_mul_of_nonneg_left hb₀ (Nat.cast_nonneg K)]
    _ < _ := by
      rw [← linear_shift γ a hn,lt_div_iff₀ (by norm_num)]
      have hv : Real.exp ((a-Real.log 2-c)*scale 2 n) * fee 0 γ (a-Real.log 2) n =
          fee 0 γ c n := by
        rw [unit,unit,← mul_assoc,price,price,← Real.exp_add]
        congr 2
        ring
      rw [← hv]
      linarith only [mul_lt_mul_of_pos_right
        (show 16*((K:ℝ)+4) < Real.exp ((a-Real.log 2-c)*scale 2 n) from by linarith)
        (fee_pos 0 γ (a-Real.log 2) hn)]

end
end Typical.FirstWindow
