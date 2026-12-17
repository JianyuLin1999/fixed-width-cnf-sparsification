import PrefixCount

/-!
# A second moment for normalized short marginals of a uniform clique
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
open Extensions Induced Signal Moments Blocks
variable {a b c d e x γ β W : ℝ}


def deviation (H : Graph n 2) (i t : ℕ) :=
  ∑ X ∈ layer i H, (((grows H X t).card:ℝ) - ideal n 2 i t)^2

theorem extensions_count (H : Graph n 2) (i t : ℕ) :
    ∑ X ∈ layer i H, ((grows H X t).card:ℝ) =
      ((i+t).choose i:ℝ)*(layer (i+t) H).card := by
  have h := (sum_prefix (by decide : 0 < 2) H i t (fun _ => 1)).symm
  simp only [sum_const,nsmul_eq_mul,mul_one,card_powersetCard] at h
  rw [h,sum_congr rfl (show ∀ Y ∈ layer (i+t) H, (Y.card.choose i:ℝ) =
      ((i+t).choose i:ℝ) from fun _ h => by rw [(mem_filter.mp h).2]),
    sum_const,nsmul_eq_mul,mul_comm]

theorem dev_expansion (n i t : ℕ) :
    ∑ H : Graph n 2, deviation H i t =
      (∑ H : Graph n 2, powerSum H i t 2)
      - 2 * ((i+t).choose i:ℝ)*(space n 2*expected n 2 (i+t))*ideal n 2 i t
      + space n 2*expected n 2 i*ideal n 2 i t^2 := by
  simp only [deviation,sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,
    ← mul_sum,extensions_count,sum_const,nsmul_eq_mul,first_moment]
  unfold powerSum
  ring

theorem dev_bound (hs : Sparse n 2 i t 2 W d) (hd : d ≤ 1) (ht : i+t ≤ n)
    (he : ((↑(i+t:ℕ)):ℝ)^2 ≤ d*n) :
    ∑ H : Graph n 2, deviation H i t ≤
      space n 2 * (5*d*ideal n 2 0 i*ideal n 2 i t^2) := by
  have hp := (space_pos n 2).le
  have hx := (ideal_pos hs.size 2 0 i).le
  have hy := (ideal_pos hs.size 2 i t).le
  have hl := expected_lower (by decide : 0 < 2) hs.size ht he
  have hc := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg ((i+t).choose i))
  rw [mul_left_comm _ (1-d),← ideal_split] at hc
  have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hp) hy
  have hf := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (expected_le (by decide : 0 < 2) n i) hp) (sq_nonneg (ideal n 2 i t))
  have hd' : d^2 ≤ d := by nlinarith [hs.err]
  have he' := mul_le_mul_of_nonneg_right hd' (mul_nonneg (mul_nonneg hp hx) (sq_nonneg (ideal n 2 i t)))
  rw [dev_expansion]
  linarith only [hu,hf,he',power_sum_moment (by decide : 0 < 2) hs]

end
end Typical.Survival
