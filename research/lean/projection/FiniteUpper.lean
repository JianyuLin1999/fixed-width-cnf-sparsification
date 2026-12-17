import TreeInterface
import FixedWorstCase

/-!
# All union sizes without a polynomial prefactor
-/
namespace Robust.Upper
open Finset Filter Scale Flagship.Projected Flagship.Grouping
open scoped Classical Topology
noncomputable section
variable {n k w p a : ℕ} {s x b δ C : ℝ}

def Sparse (k n : ℕ) (s C : ℝ) :=
  ∀ F : CNF (Fin n), Width F k →
    ∃ (m : ℕ) (G : Fin m → CNF (Fin n)), (m:ℝ) ≤ Real.exp s ∧
      Partition F G ∧ (∀ i, Width (G i) k) ∧ ∀ i, ((G i).card:ℝ) ≤ C*cost n k (level n s)

theorem whole (hn : 0 < n) (hk : 2 ≤ k) (hs : 0 ≤ s)
    (hc : alphabet k ≤ C) (he : level n s = n) : Sparse k n s C := by
  intro F hw
  refine ⟨1,fun _ => F,by simpa using Real.one_le_exp hs,
    ⟨fun _ => ⟨fun h => ⟨0,h⟩,fun h => h.choose_spec⟩,fun _ _ _ _ _ => Subsingleton.elim _ _⟩,
    fun _ => hw,?_⟩
  intro _
  rw [he,cost_self _ (by omega : 1 ≤ k)]
  have hh := signed_card hw
  rw [Fintype.card_fin] at hh
  exact (Nat.cast_le.mpr hh).trans ((signed_bound hn k).trans (mul_le_mul_of_nonneg_right hc
    (by positivity)))

theorem uncapped (hn : 0 < n) (hs : s ≤ n) (he : level n s ≠ n) :
    1 < s ∧ level n s = (n/s)*(1+Real.log (n/s)) := by
  have h₀ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : 1 < s := by
    by_contra! h
    apply he
    rw [level,min_eq_left]
    rw [Scale.ratio,max_eq_left h,div_one]
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (Real.log_nonneg h₀))
  have h₂ : n/s ≥ 1 := (one_le_div (zero_lt_one.trans h₁)).mpr hs
  refine ⟨h₁,?_⟩
  rw [level,Scale.ratio,max_eq_right h₁.le] at he ⊢
  exact min_eq_right (lt_of_not_ge fun h => he (min_eq_left h)).le

theorem leaf_exponent (hn : 0 < n) (hs : 0 ≤ s) :
    (2:ℝ)^((s/n)*n) ≤ Real.exp s := by
  rw [div_mul_cancel₀ _ (by positivity),Real.rpow_def_of_pos (by norm_num),Real.exp_le_exp]
  exact mul_le_of_le_one_left hs (by linarith only [Real.log_two_lt_d9])

theorem leaf_size (hn : 0 < n) (hp : 0 < s) (hs : s ≤ n)
    (hb : 0 < b) (hc : b ≤ C) (he : level n s = (n/s)*(1+Real.log (n/s))) (k : ℕ) :
    b*n*(Real.log (1/(s/n))/(s/n))^(k-1) ≤ C*cost n k (level n s) := by
  have ht := (one_le_div hp).mpr hs
  have h₀ := Real.log_nonneg ht
  have hx : Real.log (1/(s/n))/(s/n) = (n/s)*Real.log (n/s) := by
    rw [one_div,inv_div,div_eq_mul_inv,inv_div,mul_comm]
  rw [hx,he,cost,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hc (by positivity))
    (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)) _)
    (by positivity) (mul_nonneg (hb.le.trans hc) (by positivity))

end
end Robust.Upper
