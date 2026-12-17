import PinnedSizes

/-!
# All small anchor sizes and all large clique sizes in one event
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


theorem Margins.precise (m : Margins n j t h β γ σ Z) (ht : h ≤ t+1)
    (hz : Z = large c n) (hc : c < 1) (hb : 2*(((h:ℝ)+3)*scale 2 n) ≤ Z) :
    prob (fails (Precise h j Z : Graph n 2 → Prop)) ≤ 4*varianceRate (scale 2 n) := by
  let b := ⌊Z^2⌋₊
  let P := fun i => (Moments.Light i (j-i) b ((Z^3)⁻¹) : Graph n 2 → Prop)
  have hs (i) (hi : i ∈ range (h+1)) : prob (fails (P i)) ≤ (Z^3)⁻¹ := by
    have hi' := (Nat.le_of_lt_succ (mem_range.mp hi)).trans ht
    have hs := m.sparse hi' (Nat.add_sub_of_le (hi'.trans m.level))
    exact light_bound (by decide : 0 < 2) (Sparse.increase hs m.one (Nat.floor_le (by positivity)))
  have hu := all_tests (range (h+1)) P hs
  rw [card_range,Nat.cast_add,Nat.cast_one] at hu
  have he : fails (Precise h j Z : Graph n 2 → Prop) ⊆
      fails (Accurate j (t+1) ((Z^3)⁻¹)) ∪ fails (fun H => ∀ i ∈ range (h+1), P i H) := by
    intro H hH
    by_contra h'
    rw [mem_union,mem_fails,mem_fails,not_or,not_not,not_not] at h'
    refine mem_fails.mp hH ⟨fun i hi => h'.1 _ (hi.trans ht),?_⟩
    intro i hi X hx
    obtain ⟨h₁,h₂⟩ := enough_powers m.one hb
    exact high_point (H:=H) (l:=j-i) (X:=X) m.size m.zpos h₂ (exponential_cover m.size m.rpos hc hz hi h₁)
      (h'.2 i (mem_range.mpr (Nat.lt_succ_of_le hi))) hx
  have hfinal : 3*varianceRate (scale 2 n) + varianceRate (scale 2 n) = 4*varianceRate (scale 2 n) := by ring
  have he' := (add_le_add m.uniform_probability (hu.trans m.economy)).trans_eq hfinal
  have hadd₀ (U V : Finset (Graph n 2)) : prob (U ∪ V) ≤ prob U + prob V := by
    rw [prob,prob,prob,← add_div,← Nat.cast_add]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_union_le _ _)) (by positivity)
  have hadd := hadd₀ (fails (Accurate j (t+1) ((Z^3)⁻¹) : Graph n 2 → Prop))
    (fails (fun H => ∀ i ∈ range (h+1), P i H))
  exact (prob_mono he).trans (hadd.trans he')

theorem precise_whp (h : ℕ) (hg : 1 < γ) (hg' : γ < 2) :
    ∃ c, 0 < c ∧ WHP 2 fun n H => ∀ j : ℕ, scale 2 n ≤ j →
      (j:ℝ) ≤ γ*scale 2 n → Precise h j (large c n) H := by
  obtain ⟨β,σ,c,η,hc,hc',hη,hη',hm⟩ := margin_exists h hg hg'
  let P := fun n (j : ℕ) (H : Graph n 2) => scale 2 n ≤ j → Precise h j (large c n) H
  have hh : WHP 2 fun n H => ∀ j ≤ cutoff 2 γ n, P n j H := by
    apply many_layers (le_refl 2) (by linarith : 0 < γ) hg'.le (by norm_num : (0:ℝ) ≤ 4)
    filter_upwards [hm,((scale_top (le_refl 2)).const_mul_atTop hη).eventually_ge_atTop h,
      margin (le_refl 2) hc (2*(h+3:ℝ)) 1] with n m h₁ h₂ j hj
    by_cases hl : scale 2 n ≤ (j:ℝ)
    · have ht : cutoff 2 η n+1 ≤ j := by
        have h : (cutoff 2 η n:ℝ) ≤ η*scale 2 n := Nat.floor_le (mul_nonneg hη.le m.rpos.le)
        exact Nat.cast_lt (α:=ℝ) |>.mp (h.trans_lt ((mul_lt_of_lt_one_left m.rpos hη').trans_le hl))
      rw [pow_one,mul_assoc] at h₂
      have ht' : h ≤ cutoff 2 η n := Nat.le_floor h₁
      simpa only [P,hl,true_implies] using
        (m.shift hg'.le ht hj (by linarith)).precise (by omega) rfl hc' h₂
    have he : fails (P n j) = ∅ := eq_empty_of_forall_notMem fun _ hx =>
      mem_fails.mp hx fun h => False.elim (hl h)
    rw [he]
    simp only [prob,card_empty,Nat.cast_zero,zero_div]
    exact mul_nonneg (by norm_num) (variance_pos m.rpos).le
  refine ⟨c,hc,hh.mono ?_⟩
  exact Eventually.of_forall fun _ _ hH j hj hj' => hH j (Nat.le_floor hj') hj

end
end Typical.Survival
