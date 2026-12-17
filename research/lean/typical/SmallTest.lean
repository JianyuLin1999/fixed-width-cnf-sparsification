import SumLast

/-!
# Uniform marked correlation for small samples from the uniform clique law
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
open Extensions Induced Signal Moments Blocks
variable {a b c d e x γ β W : ℝ}
open Links
variable {K Z : ℝ} {q : ℕ} {B : Point n}


theorem ordinary (F : Finset (Point n)) (hx : X ∈ layer i H)
    (hw : X ∉ rare H F t i h e) (hy : Y ∈ short h X) :
    |center H F X Y| ≤ 3*e*2^t*(Links.ratio i*n) := by
  apply le_of_not_gt
  intro hh
  obtain ⟨hs,hc⟩ := mem_short.mp hy
  exact hw (mem_biUnion.mpr ⟨Y.card,mem_range.mpr hc,mem_biUnion.mpr
    ⟨Y,mem_sets.mpr rfl,mem_filter.mpr ⟨hx,hs,hh⟩⟩⟩)

theorem Calibrated.test_count (hc : Calibrated H j t x e) (hi : i ≤ t)
    (hl : h*(2*exceptionalSize t e*((t:ℝ)*2^t)^h/n) ≤ e)
    (F : Finset (Point n)) (g : Point n → Point n → ℝ)
    (hb : 0 ≤ b) (hg : ∀ X, X.card = i → ∀ Y ∈ short h X, |g X Y| ≤ b) :
    |∑ X ∈ layer (i+1) H, cut (test H F h g) X| ≤
    (8*e*(2^t)^2*b)*ideal n 2 0 (i+1) := by
  let R := rare H F t i h e
  let L := Links.ratio i*n
  let U := 2^t*(b*(3*e*2^t*L))
  let V := 2^t*(b*(2*2^t*L))
  have he := hc.error
  have hp : 0 ≤ L := mul_nonneg (ratio_pos i).le (Nat.cast_nonneg n)
  have hU : 0 ≤ U := by unfold U; positivity
  have hV : 0 ≤ V := by unfold V; positivity
  have hh (X) (hx : X ∈ layer i H) :
      |∑ v ∈ nexts H X, test H F h g X v| ≤ U+flag (X ∈ R)*V := by
    have hX := uniform_layer H _ _ hx
    by_cases h : X ∈ R
    · rw [flag_yes h,one_mul]
      exact (center_total F (hX.le.trans hi) hb (hg X hX) (by positivity)
        (fun Y hy => center_abs hc.size hc.common (by linarith [hc.comparison,hc.small])
          hi hX (mem_short.mp hy).1)).trans (le_add_of_nonneg_left hU)
    exact (center_total F (hX.le.trans hi) hb (hg X hX) (by positivity)
      (fun Y hy => ordinary F hx h hy)).trans (le_add_of_nonneg_right
        (mul_nonneg (flag_nn _) hV))
  have hr : ∑ X ∈ layer i H, flag (X ∈ R) ≤ e*ideal n 2 0 i := by
    rw [flag_sum]
    apply le_trans _ (hc.rare_count hi hl F)
    exact Nat.cast_le.mpr (card_le_card (fun _ hh => (@Finset.mem_filter _ (Membership.mem R) (fun _ => Classical.propDecidable _) _ _).mp hh |>.2))
  have hs := hc.accurate.small (i:=i) (by omega)
    (hi.trans ((Nat.le_succ t).trans hc.length)) hc.small hc.size
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < ↑(i+1:ℕ) by positivity)
  rw [← abs_of_pos (show (0:ℝ) < ↑(i+1:ℕ) by positivity),← abs_mul,sum_clique_tip,Nat.abs_cast]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum hh).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_right hs hU) (mul_le_mul_of_nonneg_right hr hV)).trans_eq
  rw [Nat.cast_add,Nat.cast_one,mul_left_comm _ _ (ideal _ _ _ _),root_step]
  unfold U V L
  ring

theorem Calibrated.mixed (hc : Calibrated H j t x e)
    (hl : h*(2*exceptionalSize t e*((t:ℝ)*2^t)^h/n) ≤ e)
    (hd : 18*e*(2^t)^2 ≤ d) : Mixed H (layer j H) h t d := by
  intro i hi F g b hb hg
  have hj : i+1 ≤ j := (Nat.add_le_add_right hi 1).trans hc.length
  rw [deleted _ (uniform_layer H j) hj]
  have he := hc.error
  have hu (X) (hx : X ∈ layer (i+1) H) :
      |cut (test H F h g) X| ≤ 2^t*(b*2^t) := by
    apply (avg_abs _ _).trans
    apply avg_le (by positivity)
    intro v hv
    have h : (X.erase v).card = i := by rw [card_erase_of_mem hv,uniform_layer H _ _ hx,Nat.add_sub_cancel]
    exact test_abs hc.size F (h.le.trans hi) hb (hg _ h) v
  apply (hc.accurate.compare (Nat.add_le_add_right hi 1) hj hc.small he.le hc.size
    (by positivity) (by positivity) hu (hc.test_count hi hl F g hb hg)).trans
  linarith only [mul_le_mul_of_nonneg_left hd hb]

end
end Typical.Survival
