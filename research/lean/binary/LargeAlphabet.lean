import SparseDesign

/-!
# Polynomially many letters, simultaneously for all tests
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {F G : CNF n} {S U : Set (Assignment n)} {i j : Fin n} {b₁ b₂ : Bool} {c : Clause n}


theorem slow (k : ℕ) (hρ : 0 < ρ) :
    Tendsto (fun N : ℕ => (N:ℝ)^k * Real.exp (-ρ*N)) atTop (𝓝 0) := by
  have ha : Real.exp (-ρ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  simpa only [← Real.exp_nat_mul,mul_comm (↑_ : ℝ) (-ρ)] using
    tendsto_pow_const_mul_const_pow_of_lt_one k (Real.exp_pos _).le ha

theorem failure_small (hK : 0 < K) :
    ∀ᶠ N : ℕ in atTop, failure (N^(K+2)) N (N^K) < 1 := by
  have ha := (slow (K+2) (by norm_num : (0:ℝ) < 1/2)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/3))
  have hb := (slow ((K+2)*2) (by norm_num : (0:ℝ) < 1/2)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/3))
  have hx : 2 * Real.exp (-2) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv,div_lt_iff₀ (by positivity)]
    linarith [Real.add_one_le_exp 2]
  have hc := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hx).comp
    (tendsto_pow_atTop (n := K+2) (by omega))).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/3))
  filter_upwards [ha,hb,hc,eventually_ge_atTop 1] with N ha hb hc hN
  change (2 * Real.exp (-2))^(N^(K+2)) < 1/3 at hc
  rw [mul_pow,← Real.exp_nat_mul] at hc
  have hn : (N:ℝ) ≤ (N:ℝ)^K := by
    simpa only [pow_one] using pow_le_pow_right₀
      (show 1 ≤ (N:ℝ) by exact_mod_cast hN) hK
  unfold failure
  push_cast
  rw [show -(4 * (N:ℝ)^(K+2))/2 = (N:ℝ)^(K+2) * (-2) by ring]
  push_cast at hc
  rw [pow_mul] at hb
  have hl := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (show -((N:ℝ)^K)/2 ≤ -(1/2:ℝ)*N by linarith)) (by positivity : 0 ≤ (N:ℝ)^(K+2))
  rw [show -(N:ℝ)/2 = -(1/2:ℝ)*N by ring]
  linarith only [ha,hb,hc,hl]

theorem alphabet_exists (hK : 0 < K) (hr : 0 < ρ) :
    ∀ᶠ N : ℕ in atTop, ∃ Y : Alphabet (N^(K+2)) ((N^K)^2), Regular Y N (N^K) ρ := by
  have ha := (slow (K*2) hr).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [ha,failure_small hK,eventually_ge_atTop 4] with N ha hf hn
  have hh : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp : 4 ≤ (N:ℝ) := by exact_mod_cast hn
  have he : 1 ≤ (N:ℝ)^(K+2) := one_le_pow₀ (by linarith)
  rw [pow_mul] at ha
  refine sparse_design (by positivity) ?_ ?_ ?_ hf <;> push_cast
  · rw [pow_add]
    field_simp
    linarith
  · rw [pow_add]
    field_simp
    linarith [pow_le_pow_left₀ (by norm_num) hp 3]
  · linarith only [ha,he]

end
end Flagship.Binary
