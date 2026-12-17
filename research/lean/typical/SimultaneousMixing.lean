import MarkedMixing

/-!
# One random graph works at every layer between the mode and a fixed subcritical cutoff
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


theorem Margins.shift (m : Margins n j t h β γ σ Z)
    (hg : γ ≤ 2) (hj : t+1 ≤ i) (hi : i ≤ cutoff 2 γ n) (hg' : 0 < γ) :
    Margins n i t h β γ σ Z := by
  have hu := (Nat.cast_le.mpr hi).trans (Nat.floor_le (mul_nonneg hg'.le m.rpos.le))
  exact ⟨m.size,hj,m.positive,m.lower,hu.trans (mul_le_mul_of_nonneg_right hg m.rpos.le),
    m.shorter,m.secant,m.first,hu,m.big,m.small,m.var,m.poly,m.tests,m.edges⟩

theorem Margins.uniform_probability (m : Margins n j t h β γ σ Z) :
    prob (fails (Accurate j (t+1) ((Z^3)⁻¹) : Graph n 2 → Prop)) ≤
      3*varianceRate (scale 2 n) := by
  have hl (i) (hi : i ∈ range (t+1+1)) :
      prob (fails (Close i (j-i) ((Z^3)⁻¹) : Graph n 2 → Prop)) ≤ 3*(Z^3)⁻¹ := by
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    have he := Nat.add_sub_of_le (hi'.trans m.level)
    exact tv_probability m.error (m.sparse hi' he) (by linarith [m.smallError])
      (by rw [he];exact m.collision.1) (by rw [he];exact m.collision.2)
  have hh := all_tests (range (t+1+1)) (fun i => Close i (j-i) ((Z^3)⁻¹)) hl
  have hz := m.zpos
  have hr := m.rpos
  have hp : (↑(t+1+1:ℕ):ℝ) ≤ Z := by
    push_cast
    linarith [m.shorter,m.lower,m.polyBound (show 1 ≤ 4 by decide),pow_one (scale 2 n)]
  have hx : scale 2 n^4 ≤ Z^2 := by
    linarith [m.poly,show 0 ≤ scale 2 n^4 by positivity,le_self_pow₀ m.one (show (2:ℕ) ≠ 0 by decide)]
  apply le_trans (prob_mono (show fails (Accurate j (t+1) ((Z^3)⁻¹) : Graph n 2 → Prop) ⊆
    fails (fun H => ∀ i ∈ range (t+1+1), Close i (j-i) ((Z^3)⁻¹) H) from fun _ h =>
      mem_fails.mpr fun h' => mem_fails.mp h fun i hi => h' i (mem_range.mpr (Nat.lt_succ_of_le hi)))) (hh.trans ?_)
  rw [card_range,varianceRate]
  apply (mul_le_mul_of_nonneg_right hp (by positivity)).trans
  field_simp
  linarith

theorem simultaneous (h : ℕ) (hg : 1 < γ) (hg' : γ < 2) :
    ∃ c η, 0 < c ∧ c < 1 ∧ 0 < η ∧ η < 1 ∧
      WHP 2 (fun n H => ∀ j ≤ cutoff 2 γ n, cutoff 2 η n+1 ≤ j →
        Plentiful j H ∧ Mixed H (layer j H) h (cutoff 2 η n) (price c (scale 2 n))) := by
  obtain ⟨β,σ,c,η,hc,hc',hη,hη',hm⟩ := margin_exists h hg hg'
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
  exact (m.shift hg'.le hl hi (by linarith)).tested hH.1 (hH.2 i hi hl)

end
end Typical.Survival
