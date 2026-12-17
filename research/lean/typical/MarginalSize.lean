import MarginalTransfer

/-!
# Normalizing the large layer and all short layers in the same host
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
open Extensions Induced Signal Moments Blocks
variable {a b c d e x γ β W : ℝ}


def Accurate (j t : ℕ) (e : ℝ) (H : Graph n 2) :=
  ∀ i ≤ t, Close i (j-i) e H

theorem Accurate.root (ha : Accurate j t e H) :
    |((layer j H).card:ℝ)-ideal n 2 0 j| ≤ e*ideal n 2 0 j := by
  have h := (ha 0 (Nat.zero_le _)).sizes
  have he : layer 0 H = {∅} := by
    rw [← grows_empty (by decide : 0 < 2),grows_zero]
  have hI : ideal n 2 0 0 = 1 := by simp
  simpa only [Nat.zero_add,Nat.sub_zero,he,card_singleton,Nat.cast_one,
    Nat.choose_zero_right,one_mul,mul_one,hI] using h

theorem Accurate.plenty (ha : Accurate j t e H) (he : e ≤ 1/2) (hn : 0 < n) :
    Plentiful j H := by
  unfold Plentiful
  linarith [(abs_le.mp ha.root).1,mul_le_mul_of_nonneg_right he (ideal_pos hn 2 0 j).le]

theorem Accurate.small (ha : Accurate j t e H) (hi : i ≤ t) (hj : i ≤ j)
    (he : e ≤ 1/2) (hn : 0 < n) : ((layer i H).card:ℝ) ≤ 2*ideal n 2 0 i := by
  have hr := (abs_le.mp ha.root).2
  have hs := (abs_le.mp (ha i hi).sizes).1
  rw [Nat.add_sub_of_le hj, mul_assoc e] at hs
  have hp := ideal_pos hn 2 i (j-i)
  have hl := ideal_split n 2 i (j-i)
  rw [Nat.add_sub_of_le hj] at hl
  have hc := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (j.choose i))
  rw [mul_sub,mul_left_comm _ e,← hl] at hc
  apply le_of_mul_le_mul_left _ hp
  linarith only [hc,hs,mul_le_mul_of_nonneg_right he
    (mul_nonneg (ideal_pos hn 2 0 i).le hp.le)]

theorem Accurate.compare (ha : Accurate j t e H) (hi : i ≤ t) (hj : i ≤ j)
    (he : e ≤ 1/2) (he' : 0 ≤ e) (hn : 0 < n) (hd : 0 ≤ d)
    {f : Point n → ℝ} (hb : 0 ≤ b) (hf : ∀ X ∈ layer i H, |f X| ≤ b)
    (hs : |∑ X ∈ layer i H, f X| ≤ d*ideal n 2 0 i) :
    |law (layer j H) i f| ≤ 2*(d+b*e) := by
  have heq := Nat.add_sub_of_le hj
  exact heq ▸ (ha i hi).compare hn hd he' (heq.symm ▸ ha.plenty he hn) hb hf hs

end
end Typical.Survival
