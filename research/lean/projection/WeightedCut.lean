import CappedGraph
import Dual

/-!
# Weighted cut bounds from the dual-row second moment

A cut estimate on ordinary subsets extends with the same constant to
functions with values in [0,1]. This will allow a direct comparison of
weighted counts of legal templates.
-/
namespace Robust.Mixing
open Finset
open scoped Classical
noncomputable section
variable {A : Type} [Fintype A] {f g : A → ℝ} {d : ℕ} {B : ℝ}

def UnitWeight (f : A → ℝ) := ∀ x, 0 ≤ f x ∧ f x ≤ 1

theorem choose_set (hf : UnitWeight f) (w : A → ℝ) :
    ∃ S : Finset A, (∑ i, f i * w i) ≤ ∑ i ∈ S, w i := by
  refine ⟨univ.filter fun i => 0 ≤ w i,?_⟩
  rw [sum_filter]
  apply sum_le_sum
  intro i _
  split_ifs with hi
  · exact mul_le_of_le_one_left hi (hf i).2
  exact mul_nonpos_of_nonneg_of_nonpos (hf i).1 (lt_of_not_ge hi).le

def bilinear (K : A → A → ℝ) (f g : A → ℝ) := ∑ x, ∑ y, f x*g y*K x y

theorem cut_upper (K : A → A → ℝ) (h : ∀ S T : Finset A, (∑ x ∈ S, ∑ y ∈ T, K x y) ≤ B)
    (hf : UnitWeight f) (hg : UnitWeight g) : bilinear K f g ≤ B := by
  obtain ⟨S,hs⟩ := choose_set hf (fun x => ∑ y, g y*K x y)
  obtain ⟨T,ht⟩ := choose_set hg (fun y => ∑ x ∈ S, K x y)
  simp only [mul_sum,← mul_assoc] at hs ht
  rw [sum_comm,sum_comm (f:=fun y x => K x y)] at ht
  exact hs.trans (ht.trans (h S T))

def Mixed (K : A → A → ℝ) (B : ℝ) :=
  ∀ f g, UnitWeight f → UnitWeight g → |bilinear (fun x y => K x y-1) f g| ≤ B * size A ^ 2

theorem weighted (K : A → A → ℝ) (h : ∀ S T : Finset A,
    |∑ x ∈ S, ∑ y ∈ T, (K x y-1)| ≤ B * size A ^ 2) : Mixed K B := by
  intro f g hf hg
  refine abs_le'.mpr ⟨cut_upper _ (fun S T => (abs_le'.mp (h S T)).1) hf hg,?_⟩
  have hr := cut_upper (fun x y => -(K x y-1)) (B:=B * size A ^ 2) (fun S T => by
    simp only [sum_neg_distrib]
    exact (abs_le'.mp (h S T)).2) hf hg
  simpa only [bilinear,mul_neg,sum_neg_distrib] using hr

def dual (x y : Flagship.Dual.Row d) : ℝ :=
  if Flagship.Dual.compatible x y then 4 else 0

open Flagship.Dual in
theorem dual_square (S T : Finset (Row d)) :
    (∑ x ∈ S, ∑ y ∈ T, (dual x y-1))^2 ≤ 9 * Flagship.Dual.size d ^ 7 := by
  have h (x : Row d) : (∑ y ∈ T, (dual x y-1)) =
      4 * ((slice T x).card:ℝ) - T.card := by
    rw [sum_sub_distrib]
    simp only [dual,Flagship.Dual.slice,← sum_filter,sum_const,nsmul_eq_mul,one_mul,mul_comm]
  simp_rw [h]
  refine (sq_sum_le_card_mul_sum_sq (s:=S) (f:=fun x =>
      4 * ((slice T x).card:ℝ) - T.card)).trans ?_
  have hs := Nat.cast_le (α:=ℝ) |>.mpr (card_le_univ S)
  have ht := Nat.cast_le (α:=ℝ) |>.mpr (card_le_univ T)
  rw [card_Row] at hs ht
  have hn := Flagship.Dual.size_pos d
  have hh := (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun _ _ _ => sq_nonneg _)).trans (slice_energy T)
  apply (mul_le_mul hs hh (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans
  linarith only [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 9*Flagship.Dual.size d^5)]

theorem dual_mixed (hb : 0 ≤ B) (h : 9 ≤ B^2 * Flagship.Dual.size d) :
    Mixed (dual (d:=d)) B := by
  apply weighted
  intro S T
  have hd := Flagship.Dual.size_pos d
  rw [size,Flagship.Dual.card_Row]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  apply (dual_square S T).trans
  linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ Flagship.Dual.size d^7)]

end
end Robust.Mixing
