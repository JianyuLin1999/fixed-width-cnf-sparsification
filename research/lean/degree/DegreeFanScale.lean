import DegreeFanLog

/-!
# The explicit sampling ratio can exceed any fixed fraction of the logarithm
-/
namespace Flagship.Containers.Routing.Degree
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {W T : Finset V}
variable {m k : ℕ} {z : Fin m} {p a : ℝ}

theorem fan_scale {c γ : ℝ} (hc : 0 < c) (hg : 0 < γ) (hg' : γ < 1) (s : ℕ) :
    ∃ m ≥ s, 3 ≤ m ∧ γ * Real.log (m+1) ≤ Real.log (m+1)/(1+fanTime m) ∧
      Real.log 8 < c * (γ * Real.log (m+1)) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (max (s:ℝ) 3)
    (max (4*γ/(1-γ)) (Real.exp (Real.log 8/(c*γ)))))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hn
  obtain ⟨hs,ht⟩ := max_lt_iff.mp h₁
  obtain ⟨hu,hx⟩ := max_lt_iff.mp h₂
  have hn' : (3:ℕ) ≤ n := by exact_mod_cast ht.le
  have hnn : n ≤ n^2 := by nlinarith
  have h : (n:ℝ) ≤ ↑(n^2:ℕ) := by exact_mod_cast hnn
  have hp : 0 < (n:ℝ) := by linarith
  refine ⟨n^2,(show s ≤ n by exact_mod_cast hs.le).trans hnn,hn'.trans hnn,?_,?_⟩
  · have hl : Real.log (↑(n^2:ℕ)+1) ≤ 4*n := by
      refine (Real.log_le_log (by linarith)
        (show ((↑(n^2:ℕ):ℝ)+1) ≤ (2*(n:ℝ))^2 by push_cast; nlinarith)).trans ?_
      rw [Real.log_pow]
      push_cast
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 2*(n:ℝ))]
    have ha : γ * fanTime (n^2) ≤ 1-γ := by
      rw [fanTime,←mul_div_assoc,div_le_iff₀ (by linarith : (0:ℝ) < ↑(n^2:ℕ)),Nat.cast_pow]
      push_cast at hl
      refine (mul_le_mul_of_nonneg_left hl hg.le).trans ?_
      have hi := mul_le_mul_of_nonneg_right ((div_lt_iff₀ (by linarith)).mp hu).le hp.le
      nlinarith only [hi]
    rw [le_div_iff₀ (by linarith [(fan_time (show 2 ≤ n^2 by omega)).1]),
      mul_comm γ,mul_assoc]
    exact mul_le_of_le_one_right (Real.log_nonneg (by linarith)) (by linarith)
  rw [←mul_assoc,←div_lt_iff₀' (by positivity),Real.lt_log_iff_exp_lt (by linarith)]
  linarith

end
end Flagship.Containers.Routing.Degree
