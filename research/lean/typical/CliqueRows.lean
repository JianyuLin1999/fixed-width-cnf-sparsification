import DependentTail

/-!
# Overlap in a vertex subset, including the diagonal term

The term for intersection size two fixes the leading loss. For every
larger intersection, convexity of the number of shared edges bounds
the remaining factor by a power with base at most one.
-/
namespace Typical.Dense
open Finset Extensions Moments Dependent Induced
open scoped Classical
noncomputable section
variable {n j u : ℕ} {X U : Point n} {z : ℝ}

theorem count (U X : Point n) (j u : ℕ) :
    ((U.powersetCard j).filter (fun Y => (Y ∩ X).card = u)).card ≤
      X.card.choose u * U.card.choose (j-u) := by
  rw [← card_powersetCard u X,← card_powersetCard (j-u) U,← card_product]
  apply card_le_card_of_injOn (fun Y => (Y ∩ X,Y \ X))
  · intro Y hy
    obtain ⟨hY,hi⟩ := mem_filter.mp hy
    obtain ⟨hs,hj⟩ := mem_powersetCard.mp hY
    have he := card_inter_add_card_sdiff Y X
    rw [hj,hi] at he
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,hi⟩,
      mem_powersetCard.mpr ⟨sdiff_subset.trans hs,show (Y \ X).card = j-u by omega⟩⟩
  · intro Y _ Z _ he
    have h := congrArg (fun w : Point n × Point n => w.2 ∪ w.1) he
    simpa only [sdiff_union_inter] using h

def slope (j : ℕ) := Real.exp (((j:ℝ)+1)*Real.log 2/2)

theorem overlap_cost (hu : 2 ≤ u) (hj : u ≤ j)
    (hz : 0 ≤ z) (hs : z * slope j ≤ 1) :
    z^u * 2^(u.choose 2) ≤ 2*z^2 := by
  have h : (2:ℝ)^(u.choose 2) ≤ 2 * (slope j)^(u-2) := by
    unfold slope
    rw [← Real.exp_nat_mul,← Real.exp_log (show (0:ℝ)<2 by norm_num)]
    rw [Real.log_exp,← Real.exp_add,← Real.exp_nat_mul,Real.exp_le_exp,
      Nat.cast_choose_two,Nat.cast_sub hu,Nat.cast_ofNat,Real.exp_log (by norm_num : (0:ℝ)<2)]
    have ha : (2:ℝ) ≤ u := by exact_mod_cast hu
    have hb : (u:ℝ) ≤ j := by exact_mod_cast hj
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))
      (Real.log_pos (by norm_num : (1:ℝ)<2)).le]
  have hq : (z * slope j)^(u-2) ≤ 1 :=
    pow_le_one₀ (mul_nonneg hz (Real.exp_pos _).le) hs
  apply (mul_le_mul_of_nonneg_left h (pow_nonneg hz u)).trans
  nth_rw 1 [show u = 2+(u-2) by omega]
  rw [pow_add]
  rw [mul_pow] at hq
  linarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg z)]

def Z (s j : ℕ) := (j:ℝ)^2 / s

theorem factor (hs : 0 < U.card) (hx : X.card = j) (hu : 2 ≤ u) (hj : u ≤ j)
    (hz : Z U.card j * slope j ≤ 1) :
    (((U.powersetCard j).filter (fun Y => (Y ∩ X).card = u)).card : ℝ) *
      2^(u.choose 2) / 2^(j.choose 2) ≤
       2 * (Z U.card j)^2 * ideal U.card 2 0 j := by
  have hc := (count U X j u).trans (Nat.mul_le_mul_right _ (Nat.choose_le_pow X.card u))
  rw [hx] at hc
  have hd := (Nat.cast_le.mpr hc : (_:ℝ) ≤ _)
  rw [Nat.cast_mul,Nat.cast_pow] at hd
  have hh := hd.trans (mul_le_mul_of_nonneg_left (choose_ratio hs hj)
    (show 0 ≤ (j:ℝ)^u by positivity))
  have ht : ((U.powersetCard j).filter (fun Y => (Y ∩ X).card = u)).card ≤
      (Z U.card j)^u * ((U.card:ℝ)^j/j.factorial) := by
    apply hh.trans_eq
    rw [← mul_assoc,← mul_pow,Z,pow_two,mul_div_assoc]
  have hp := overlap_cost hu hj (by unfold Z; positivity) hz
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht
    (show 0 ≤ (2:ℝ)^(u.choose 2) by positivity)) (show 0 ≤ (2:ℝ)^(j.choose 2) by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hp (ideal_pos hs 2 0 j).le)
  unfold ideal Extensions.volume
  norm_num
  exact le_of_eq (by ring)

end
end Typical.Dense
