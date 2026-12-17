import MarginalRates

/-!
# Linear lower tail even for a single deletion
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


theorem Precise.first (hp : Precise h j Z H) (hz : 256 ≤ Z)
    (hn : 0 < n) (hf : Ranked h F) :
    (1-(1+8*Z⁻¹)*tick F j)*(layer j H).card ≤ ((avoids (layer j H) F).card:ℝ) := by
  have hs : layer j H ⊆ avoids (layer j H) F ∪ F.biUnion (pinned H j) := by
    intro X hx
    by_cases hg : Free F X
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hg⟩)
    simp only [Free,not_forall,not_not] at hg
    obtain ⟨Y,hy,hy'⟩ := hg
    exact mem_union_right _ (mem_biUnion.mpr ⟨Y,hy,mem_filter.mpr ⟨hx,hy'⟩⟩)
  have hi := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hs).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)))
  rw [Nat.cast_add,Nat.cast_sum] at hi
  have h : (∑ Y ∈ F, ((pinned H j Y).card:ℝ)) ≤
      (1+8*Z⁻¹)*tick F j*(layer j H).card := by
    rw [tick,toll,mul_sum,sum_mul]
    exact sum_le_sum fun Y hy => hp.pin hz hn (hf Y hy).2
  linarith only [hi,h]

theorem large_enough (hc : 0 < c) :
    ∀ᶠ n in atTop, 256 ≤ large c n ∧ ∀ j : ℕ, (j:ℝ) ≤ 2*scale 2 n →
      8*(large c n)⁻¹ * j ≤ 1 := by
  filter_upwards [margin (le_refl 2) hc 16 1,margin (le_refl 2) hc 256 0]
    with n h₁ h₂
  rw [pow_one] at h₁
  rw [pow_zero,mul_one] at h₂
  refine ⟨h₂,?_⟩
  intro j hj
  have hz : 0 < large c n := Real.exp_pos _
  rw [mul_right_comm,← div_eq_mul_inv, div_le_iff₀ hz]
  unfold large
  linarith

end
end Typical.Survival
