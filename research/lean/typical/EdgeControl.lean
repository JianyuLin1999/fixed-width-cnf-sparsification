import EdgeGame

/-!
# Uniform additive error and exponentially accurate reciprocal budgets
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}
open Extensions Induced Signal Moments Blocks Links Packing
variable {γ β η θ ρ p R ξ δ : ℝ}
variable {Z σ : ℝ} {l m : ℕ}
variable {e : ℝ} {φ ψ : Point n → ℝ}
open Function
variable {k : ℕ} {v w : Fin n} {f : Fin n → Fin k}


def reciprocalBudget (n k : ℕ) := ⌊(n:ℝ)^2/4/k⌋₊

theorem inverse_budget (hn : 0 < n) (k : ℕ) :
    available n (reciprocalBudget n k) ≤ 1/(k:ℝ) := by
  rw [available,div_le_iff₀ (by positivity),one_div_mul_eq_div,mul_comm]
  rw [←le_div_iff₀ (by norm_num : (0:ℝ)<4),div_right_comm]
  exact Nat.floor_le (by positivity)

theorem control_reciprocal (hn : 0 < n) (hu : Moon j δ c H) (hv : Colorable j c H)
    (hδ : δ ≤ 1/2) (hk : 0 < k) (hp : 1/(k:ℝ)*j ≤ δ) :
    |survivor H j (reciprocalBudget n k) - envelope 1 (1/(k:ℝ)) j| ≤ price c (scale 2 n) := by
  have ht : (n:ℝ)^2/4/k ≤ (reciprocalBudget n k:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have he := hu.lower hδ (inverse_budget hn k) hp
  have hf := hv.upper hu.1 hk ht
  exact abs_le.mpr (by constructor <;> linarith only [he,hf])

theorem survivor_le (H : Graph n 2) (j m : ℕ) : survivor H j m ≤ 1 :=
  (minimizer_le (empty_subset _) (by simp : (∅ : Finset (Point n)).card ≤ m) j).trans
    (div_le_one_of_le₀ (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity))

theorem control_uniform (hn : 0 < n) (hu : Moon j δ c H) (hv : Colorable j c H)
    (hδ : δ ≤ 1/2) (hp : available n m*j ≤ δ) :
    envelope 1 (available n m) j - price c (scale 2 n) ≤ survivor H j m ∧
      survivor H j m ≤ Real.exp (2*(available n m*j)^2)*envelope 1 (available n m) j +
        price c (scale 2 n) := by
  refine ⟨hu.lower hδ le_rfl hp,?_⟩
  by_cases he : m = 0
  · subst m
    have h : available n 0 = 0 := by simp [available]
    simp only [h,zero_mul,zero_pow (by decide : 2 ≠ 0),mul_zero,Real.exp_zero,one_mul]
    rw [envelope]
    simp only [line,mul_zero,sub_zero,prod_const_one]
    exact (survivor_le H j 0).trans (le_add_of_nonneg_right (price_pos _ _).le)
  have h₁ : 0 < available n m := by unfold available; positivity
  obtain ⟨k,hk,hq,hq'⟩ := reciprocal_round h₁
  have ht := (reciprocal_price hn k m).mp hq
  exact (hv.upper hu.1 hk (ht.trans (le_add_of_nonneg_right zero_le_one))).trans
    (add_le_add (envelope_round h₁.le (hp.trans hδ) hq hq') le_rfl)

end
end Typical.Survival
