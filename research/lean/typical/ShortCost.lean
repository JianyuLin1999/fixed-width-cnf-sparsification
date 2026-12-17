import StarRecursion

/-!
# One coefficient budget for the low-degree polynomial and its error
-/
namespace Typical.Survival
open Finset Filter Extensions
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a d : ℝ}

def bill (j t : ℕ) := ∑ s ∈ range (t+1), (j.choose s:ℝ)*4^s

theorem bill_one (j t : ℕ) : 1 ≤ bill j t := by
  apply le_trans _ (single_le_sum (f:=fun s => (j.choose s:ℝ)*4^s)
    (fun _ _ => by positivity) (mem_range.mpr (show 0 < t+1 by omega)))
  simp

theorem bill_pow (ht : h ≤ t) (hj : t ≤ j) : (2:ℝ)^h ≤ bill j t := by
  apply le_trans _ (single_le_sum (f:=fun s => (j.choose s:ℝ)*4^s)
    (fun _ _ => by positivity) (mem_range.mpr (show h < t+1 by omega)))
  exact (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 4) _).trans
    (le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.choose_pos (ht.trans hj)))

theorem bill_pay {K : Finset ℕ} {p : ℕ → ℝ} (hs : ∀ i ∈ K, i ≤ t)
    (hd : 0 ≤ d) (hp : ∀ i ∈ K, p i ≤ (j.choose i:ℝ)*(4^i*d)) :
    ∑ i ∈ K, p i ≤ bill j t*d := by
  rw [bill,sum_mul]
  apply (sum_le_sum hp).trans
  simp only [← mul_assoc]
  exact sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (hs i hi)))
    (fun _ _ _ => by positivity)

theorem short_sum (X : Point n) (t : ℕ) (p : Point n → ℝ) :
    ∑ Y ∈ short t X, p Y = ∑ i ∈ range t, ∑ Y ∈ X.powersetCard i, p Y := by
  have he (Y) (hy : Y ∈ short t X) : Y.card ∈ range t := mem_range.mpr (mem_short.mp hy).2
  rw [← sum_fiberwise_of_maps_to he]
  refine sum_congr rfl fun i hi => ?_
  congr 1
  ext Y
  simp only [mem_filter,mem_short,mem_powersetCard]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by rw [h.2];exact mem_range.mp hi⟩,h.2⟩⟩

theorem sum_bill {p : Point n → ℝ} (hx : X.card ≤ j) (ht : h ≤ t+1)
    (hp : ∀ S ∈ short h X, p S ≤ 4^S.card) : ∑ S ∈ short h X, p S ≤ bill j t := by
  rw [short_sum,← mul_one (bill j t)]
  apply bill_pay (fun i hi => by have := mem_range.mp hi; omega) zero_le_one
  intro i hi
  have h (S : Point n) (hs : S ∈ X.powersetCard i) : p S ≤ 4^i := by
    obtain ⟨hz,hc⟩ := mem_powersetCard.mp hs
    exact (hp S (mem_short.mpr ⟨hz,hc.trans_lt (mem_range.mp hi)⟩)).trans_eq (by rw [hc])
  apply (sum_le_sum h).trans
  rw [sum_const,nsmul_eq_mul,card_powersetCard,mul_one]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose i hx)) (by positivity)

theorem short_bill (hx : X.card ≤ j) (ht : h ≤ t+1) : ((short h X).card:ℝ) ≤ bill j t := by
  simpa using sum_bill (p:=fun _ => 1) hx ht (fun _ _ => one_le_pow₀ (by norm_num))

theorem trunc_bill (F : Finset (Point n)) (hx : X.card ≤ j) (ht : s ≤ t+1) :
    |trunc F s X| ≤ bill j t := by
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_bill (p:=fun S => |diff (val F) S|) hx ht fun S _ =>
    (diff_bound _ _).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)

theorem cost_limit (hn : 0 < n) (F : Finset (Point n)) (hy : Y.card < h) :
    freq H F Y ≤ 2^h := by
  have he : (↑(row F Y ∩ nexts H Y).card:ℝ) ≤ n := by
    exact_mod_cast (card_le_univ (row F Y ∩ nexts H Y)).trans_eq (Fintype.card_fin n)
  rw [freq,div_le_iff₀ (Nat.cast_pos.mpr hn),mul_comm _ (n:ℝ)]
  exact mul_le_mul he (pow_le_pow_right₀ (by norm_num) hy.le) (by positivity) (by positivity)

end
end Typical.Survival
