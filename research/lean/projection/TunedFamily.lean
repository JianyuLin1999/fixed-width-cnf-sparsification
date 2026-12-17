import ScaleGeometry

/-!
# Finite thresholds and incidence costs at a prescribed block scale
-/
namespace Robust.Scale
open Finset Filter Design Flagship.Grouping
open scoped Classical Topology
noncomputable section
variable {k n t w W : ℕ} {s x c C T α : ℝ}

variable {ρ : ℝ} {D : ℕ}

theorem tuned (k : ℕ) (hp : 0 < ρ) (hs : ρ ≤ 1/100) :
    ∃ (D W : ℕ) (T : ℝ), 5 ≤ W ∧ 1 ≤ T ∧
      ∀ t w : ℕ, T ≤ t → W ≤ w → Tuning k t w ρ D := by
  obtain ⟨D,hd⟩ := exists_nat_gt (max (1/ρ) (128*(2*k*step k:ℝ)/ρ^2))
  have h₁ := (div_lt_iff₀ hp).mp ((le_max_left _ _).trans_lt hd)
  have h₂ := (div_lt_iff₀ (pow_pos hp 2)).mp ((le_max_right _ _).trans_lt hd)
  obtain ⟨a,ha⟩ := exists_nat_gt (4096/ρ^3)
  let W := max 5 a
  let T := max 1 (Real.exp ((Real.log (2*D)+1)/ρ))
  refine ⟨D,W,T,le_max_left _ _,le_max_left _ _,?_⟩
  intro t w ht hw
  have ht' : (1:ℝ) ≤ t := (le_max_left _ _).trans ht
  have he := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans ht)
  rw [Real.log_exp,div_le_iff₀ hp,mul_comm (Real.log t)] at he
  refine ⟨hp,hs,by exact_mod_cast ht',?_,by linarith only [h₁],by linarith only [h₂],he⟩
  have hh : (a:ℝ) ≤ w := by exact_mod_cast (le_max_right _ _).trans hw
  rw [mul_comm,← div_le_iff₀ (pow_pos hp 3)]
  exact ha.le.trans hh

theorem ready (hk : 2 ≤ k) (hw : 5 ≤ w) (ht : Tuning k t w ρ D) :
    1 ≤ Real.log t ∧ accuracy ρ t w ≤ cut ρ t w := by
  have hr := regime ht ⟨by omega,by omega,hw,le_rfl⟩ ⟨by omega,by omega,hw,le_rfl⟩
  exact ⟨hr.logt,hr.more_accurate⟩

def factor (C : ℝ) (k : ℕ) : ℝ := 1/(8*C^k*4^k)
def demand (n k : ℕ) (x : ℝ) := cost n k x * depth n x

theorem factor_pos (k : ℕ) (hc : 1 ≤ C) : 0 < factor C k := by
  have := zero_lt_one.trans_le hc
  unfold factor
  positivity

theorem factor_le (k : ℕ) (hc : 1 ≤ C) : factor C k ≤ 1 := by
  rw [factor,one_div]
  apply inv_le_one_of_one_le₀
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (by norm_num) (one_le_pow₀ hc)) (one_le_pow₀ (by norm_num))

theorem absorbed (hk : 2 ≤ k) (hp : 0 < c) (hx : 1 ≤ x) (he : c⁻¹ ≤ x)
    (hn : x ≤ n) : (n:ℝ) ≤ c*demand n k x := by
  have h₁ : 1 ≤ c*x := by rw [inv_le_iff_one_le_mul₀ hp] at he; rwa [mul_comm]
  have h₂ : x ≤ x^(k-1) := le_self_pow₀ hx (by omega)
  rw [demand,cost]
  have h₃ := one_le_mul_of_one_le_of_one_le
    (h₁.trans (mul_le_mul_of_nonneg_left h₂ hp.le)) (depth_ge hx hn)
  linarith only [mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) n)]

end
end Robust.Scale
