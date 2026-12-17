import ExponentialRows

/-!
# Unconditional uniform short-sample mixing in the random graph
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
open Packing
variable {σ η z : ℝ}


theorem short_marginals
    (hm : ∀ᶠ n in atTop, Margins n (sizeAt 2 γ n) (cutoff 2 η n) h β γ σ (large c n))
    (hg : 1 < γ) (hg' : γ < 2) :
    WHP 2 (fun n H => Accurate (sizeAt 2 γ n) (cutoff 2 η n + 1) (((large c n)^3)⁻¹) H) := by
  let P := fun n i (H : Graph n 2) => i ≤ cutoff 2 η n+1 →
    Close i (sizeAt 2 γ n-i) (((large c n)^3)⁻¹) H
  have hp : WHP 2 (fun n H => ∀ i ≤ cutoff 2 γ n, P n i H) := by
    apply many_layers (le_refl 2) (by linarith : 0 < γ) hg'.le (by norm_num : (0:ℝ) ≤ 3)
    filter_upwards [hm] with n hn i _
    by_cases hi : i ≤ cutoff 2 η n + 1
    · simpa only [P,hi,true_implies] using hn.probability hi
    have he : fails (P n i) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro H hx
      exact mem_fails.mp hx fun h => False.elim (hi h)
    rw [he]
    simp only [prob,card_empty,Nat.cast_zero,zero_div]
    exact mul_nonneg (by norm_num) (variance_pos hn.rpos).le
  apply hp.mono
  filter_upwards [hm] with n hn H hH i hi
  exact hH i (hi.trans (hn.level.trans (anchor_le _ _ _ _))) hi

theorem short_rows (hc : 0 < c)
    (hm : ∀ᶠ n in atTop, Margins n (sizeAt 2 γ n) (cutoff 2 η n) h β γ σ (large c n)) :
    WHP 2 (fun n H => Rows H (cutoff 2 η n + cutoff 2 η n) (tol (large c n))) := by
  have ht : Tendsto (large c) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((scale_top (le_refl 2)).const_mul_atTop hc)
  apply WHP.of_exponential ht
  filter_upwards [hm] with n hn
  exact hn.row_prob

theorem mixing (h : ℕ) (hg : 1 < γ) (hg' : γ < 2) :
    ∃ c η, 0 < c ∧ c < 1 ∧ 0 < η ∧ η < 1 ∧
      WHP 2 (fun n H => Plentiful (sizeAt 2 γ n) H ∧
        Mixed H (layer (sizeAt 2 γ n) H) h (cutoff 2 η n) (price c (scale 2 n))) := by
  obtain ⟨β,σ,c,η,hc,hc',hη,hη',hm⟩ := margin_exists h hg hg'
  refine ⟨c,η,hc,hc',hη,hη',?_⟩
  apply ((short_rows hc hm).and (short_marginals hm hg hg')).mono
  filter_upwards [hm] with n hn H hh
  rw [price,Real.exp_neg]
  exact hn.tested hh.1 hh.2

end
end Typical.Survival
