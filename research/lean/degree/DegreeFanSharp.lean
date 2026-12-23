import DegreeFanScale

/-!
# A bound in terms of total edge count alone cannot replace the price-density hypothesis
-/
namespace Flagship.Containers.Routing.Degree
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {W T : Finset V}
variable {m k : ℕ} {z : Fin m} {p a : ℝ}

theorem obstruction {c γ : ℝ} (hc : 0 < c) (hg : 0 < γ) (hg' : γ < 1) (s : ℕ) {l : ℕ} (hl : 0 < l) :
    ∃ (m : ℕ) (_ : s ≤ m) (_ : 3 ≤ m) (n : ℕ) (H : Graph (Fin n × Fin m)) (p : ℝ),
      SparseExample H m (m+1) ∧
      l * m * H.card ≤ (l+1) * Fintype.card (Fin n × Fin m) ∧
      0 < p ∧ p ≤ 1/2 ∧ γ * Real.log (m+1) * (1/m) ≤ p ∧
      Real.exp (-(c * p / (1/m))) < coin univ p (okay H) := by
  obtain ⟨b,hs,hb,h₁,h₂⟩ := fan_scale hc hg hg' s
  obtain ⟨n,H,p,h,he,hp,hu,hj,-,hz⟩ := fan_log hb hl
  have h₃ := h₁.trans hj
  have ht : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  refine ⟨b,hs,hb,n,H,p,h,he,hp,hu,?_,lt_trans ?_ hz⟩
  · rwa [←mul_div_assoc,mul_one,div_le_iff₀ ht,mul_comm p]
  have hw := h₂.trans_le (mul_le_mul_of_nonneg_left h₃ hc.le)
  rw [show c*p / (1/b) = c*(b*p) by field_simp,
    ←Real.exp_log (show (0:ℝ) < 1/8 by norm_num),Real.exp_lt_exp,
    Real.log_div (by norm_num) (by norm_num),Real.log_one]
  linarith

end
end Flagship.Containers.Routing.Degree
