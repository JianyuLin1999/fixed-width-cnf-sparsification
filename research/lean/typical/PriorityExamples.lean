import PriorityPlateau

/-!
# Explicit constants at the second and third integers
-/
namespace Typical.Buckets
open Finset Extensions Signal Induced Links Filter Blocks Profile Tables
open scoped Classical Topology
noncomputable section
variable {n q m j h t M s p k J D K Q : ℕ} {X Y B P A : Point n} {H : Graph n 2}
variable {u v w y z γ c d a b x e ε η δ : ℝ}
variable {pieces : ℕ → ℕ} {err : ℕ → ℝ}


theorem log_compare (hx : 0 < x) (hq : 0 < q) (h : x^q < (2:ℝ)^p) :
    Real.log x/Real.log 2 < (p:ℝ)/q := by
  have hh := Real.log_lt_log (by positivity) h
  rw [Real.log_pow,Real.log_pow] at hh
  rw [div_lt_div_iff₀ Links.log2_pos (by positivity),mul_comm]
  exact hh

theorem gain2 : sufficientCost 1 (7/10) < 22141/100000 := by
  have h := log_compare (by norm_num : (0:ℝ)<7/2) (by decide : 0 < 244)
    (p:=441) (by rw [show 441 = 244+197 by rfl,pow_add]; norm_num)
  rw [sufficientCost,show bias (7/10) = 7/2 by norm_num [bias]]
  norm_num [thinned,density,constant,Nat.factorial] at *
  linarith

theorem gain3 : sufficientCost 2 (15/16) < 8302/100000 := by
  have h := log_compare (by norm_num : (0:ℝ)<15/7) (by decide : 0 < 221)
    (p:=243) (by norm_num)
  have hh := pow_lt_pow_left₀ h
    (div_pos (Real.log_pos (by norm_num : (1:ℝ)<15/7)) Links.log2_pos).le (by decide : 2 ≠ 0)
  rw [sufficientCost,show bias (15/16) = 15/7 by norm_num [bias]]
  norm_num [thinned,density,constant,Nat.factorial,Nat.choose] at hh ⊢
  linarith

theorem second_critical_upper (hc : 22141/100000 ≤ c) (hd : δ < 1)
    (he : ∀ᶠ n in atTop, 0 ≤ err n ∧ err n ≤ δ) :
    Sharp 2 (pieceCount 1 c) err (1/16) := by
  have h := explicit_priority (le_refl 1) (by norm_num : (1:ℝ)/2 < 7/10)
    (by norm_num) (gain2.le.trans hc) hd he
  norm_num [Links.ratio] at h ⊢
  exact h

theorem third_critical_upper (hc : 8302/100000 ≤ c) (hd : δ < 1)
    (he : ∀ᶠ n in atTop, 0 ≤ err n ∧ err n ≤ δ) :
    Sharp 2 (pieceCount 2 c) err (1/64) := by
  have h := explicit_priority (by decide : 1 ≤ 2) (by norm_num : (1:ℝ)/2 < 15/16)
    (by norm_num) (gain3.le.trans hc) hd he
  norm_num [Links.ratio] at h ⊢
  exact h

end
end Typical.Buckets
