import AllMarkRanks

/-!
# Simultaneous mixing for marks of arbitrary rank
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

theorem Calibrated.test_wide (hc : Calibrated H j t x e) (hi : i ≤ t)
    (hl : rowBudget n t e ≤ e)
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
    apply le_trans _ (hc.free_count (h:=h) hi hl F)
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

theorem Calibrated.wide (hc : Calibrated H j t x e)
    (hl : rowBudget n t e ≤ e)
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
    (by positivity) (by positivity) hu (hc.test_wide hi hl F g hb hg)).trans
  linarith only [mul_le_mul_of_nonneg_left hd hb]

theorem Margins.every_rank (m : Margins n j t h β γ σ Z) (hr : Rows H (t+t) (tol Z))
    (ha : Accurate j (t+1) ((Z^3)⁻¹) H) :
    Plentiful j H ∧ ∀ r : ℕ, Mixed H (layer j H) r t Z⁻¹ :=
  ⟨ha.plenty m.smallError m.size,fun _ => (m.calibrated hr ha).wide m.wide_budget m.testCost⟩

theorem all_marks (hg : 1 < γ) (hg' : γ < 2) :
    ∃ c η, 0 < c ∧ c < 1 ∧ 0 < η ∧ η < 1 ∧
      WHP 2 (fun n H => ∀ j ≤ cutoff 2 γ n, cutoff 2 η n+1 ≤ j →
        Plentiful j H ∧ ∀ r, Mixed H (layer j H) r (cutoff 2 η n) (price c (scale 2 n))) := by
  obtain ⟨β,σ,c,η,hc,hc',hη,hη',hm⟩ := margin_exists 2 hg hg'
  let P := fun n i (H : Graph n 2) => cutoff 2 η n+1 ≤ i →
    Accurate i (cutoff 2 η n + 1) (((large c n)^3)⁻¹) H
  have hh : WHP 2 (fun n H => ∀ i ≤ cutoff 2 γ n, P n i H) := by
    apply many_layers (le_refl 2) (by linarith : 0 < γ) hg'.le (by norm_num : (0:ℝ) ≤ 3)
    filter_upwards [hm] with n m i hi
    by_cases hl : cutoff 2 η n+1 ≤ i
    · simpa only [P,hl,true_implies] using
        (m.shift hg'.le hl hi (by linarith)).uniform_probability
    have he : fails (P n i) = ∅ := eq_empty_of_forall_notMem fun _ hx =>
      mem_fails.mp hx fun h => False.elim (hl h)
    rw [he]
    simp only [prob,card_empty,Nat.cast_zero,zero_div]
    exact mul_nonneg (by norm_num) (variance_pos m.rpos).le
  refine ⟨c,η,hc,hc',hη,hη',?_⟩
  apply ((short_rows hc hm).and hh).mono
  filter_upwards [hm] with n m H hH i hi hl
  rw [price,Real.exp_neg]
  exact (m.shift hg'.le hl hi (by linarith)).every_rank hH.1 (hH.2 i hi hl)

end
end Typical.Survival
