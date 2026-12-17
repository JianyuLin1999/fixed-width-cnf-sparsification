import ShortMarginal
import DeletionLaw

/-!
# Testing short marginals of large cliques
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
open Extensions Induced Signal Moments Blocks
variable {a b c d e x γ β W : ℝ}


theorem uniform_layer (H : Graph n 2) (s : ℕ) : Uniform (layer s H) s :=
  fun _ h => (mem_filter.mp h).2

theorem law_count (H : Graph n 2) (i t : ℕ) (f : Point n → ℝ) :
    law (layer (i+t) H) i f =
      (∑ X ∈ layer i H, ((grows H X t).card:ℝ)* f X) /
        (((i+t).choose i:ℝ)*(layer (i+t) H).card) := by
  have he (B) (hb : B ∈ layer (i+t) H) :
      avg (B.powersetCard i) f = (∑ X ∈ B.powersetCard i, f X) / (i+t).choose i := by
    rw [avg,card_powersetCard,(mem_filter.mp hb).2]
  rw [law,avg,sum_congr rfl he,← sum_div,div_div,sum_prefix (by decide : 0 < 2)]

theorem Close.test_sum (hc : Close i t e H) {f : Point n → ℝ}
    (hb : 0 ≤ b) (hf : ∀ X ∈ layer i H, |f X| ≤ b) :
    |(∑ X ∈ layer i H, ((grows H X t).card:ℝ)* f X) -
        ideal n 2 i t * (∑ X ∈ layer i H, f X)| ≤
      b*(e * ideal n 2 0 i * ideal n 2 i t) := by
  rw [mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hc hb)
  rw [varSum,mul_sum]
  refine sum_le_sum fun X hx => ?_
  rw [← sub_mul,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hf X hx) (abs_nonneg _)

theorem Close.compare (hc : Close i t e H) (hn : 0 < n) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hp : Plentiful (i+t) H) {f : Point n → ℝ}
    (hb : 0 ≤ b) (hf : ∀ X ∈ layer i H, |f X| ≤ b)
    (hs : |∑ X ∈ layer i H, f X| ≤ d*ideal n 2 0 i) :
    |law (layer (i+t) H) i f| ≤ 2*(d+b*e) := by
  have hv : 0 < ((i+t).choose i:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hI := ideal_pos hn 2 0 (i+t)
  have hL : (0:ℝ) < (layer (i+t) H).card := by unfold Plentiful at hp; linarith
  have hy := ideal_pos hn 2 i t
  have hX := ideal_pos hn 2 0 i
  have hl := mul_le_mul_of_nonneg_left hp hv.le
  rw [← ideal_split] at hl
  rw [law_count,abs_div,abs_of_pos (mul_pos hv hL),div_le_iff₀ (mul_pos hv hL)]
  have hw := hc.test_sum hb hf
  have hh := (abs_sub_abs_le_abs_sub _ _).trans hw
  rw [abs_mul,abs_of_pos hy] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left hs hy.le,
    mul_le_mul_of_nonneg_left hl (show 0 ≤ d+b*e by positivity)]

theorem Close.sizes (hc : Close i t e H) :
    |((i+t).choose i:ℝ)*(layer (i+t) H).card - ideal n 2 i t*(layer i H).card| ≤
      e*ideal n 2 0 i*ideal n 2 i t := by
  have h := hc.test_sum (f:=fun _ => 1) zero_le_one (fun _ _ => by norm_num)
  simpa only [sum_const,nsmul_eq_mul,mul_one,one_mul,extensions_count] using h

end
end Typical.Survival
