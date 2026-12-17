import RainbowTotals

/-!
# Repairing a budget overrun with a bound on the number of new survivors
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
open Function
variable {k : ℕ} {v w : Fin n} {f : Fin n → Fin k}


theorem Precise.restore_bound (hp : Precise 2 j Z H) (hz : 256 ≤ Z)
    (hn : 0 < n) (hf : Uniform F 2) (G : Finset (Point n)) :
    ((avoids (layer j H) G).card:ℝ) ≤ ((avoids (layer j H) F).card:ℝ)+
      ((F \ G).card:ℝ)*(4*((j:ℝ)/n)^2 * (layer j H).card) := by
  have hs : avoids (layer j H) G ⊆ avoids (layer j H) F ∪ (F \ G).biUnion (pinned H j) := by
    intro X hx
    obtain ⟨hX,hG⟩ := mem_filter.mp hx
    by_cases h : Free F X
    · exact mem_union_left _ (mem_filter.mpr ⟨hX,h⟩)
    simp only [Free,not_forall,not_not] at h
    obtain ⟨E,he,hw⟩ := h
    exact mem_union_right _ (mem_biUnion.mpr ⟨E,mem_sdiff.mpr ⟨he,fun hh => hG E hh hw⟩,
      mem_filter.mpr ⟨hX,hw⟩⟩)
  have hi := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hs).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)))
  rw [Nat.cast_add,Nat.cast_sum] at hi
  apply hi.trans
  apply add_le_add le_rfl
  rw [←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun E he => ?_
  have h := hf E (mem_sdiff.mp he).1
  apply (hp.pin hz hn h.le).trans
  rw [h,unitPrice,show factor 2 = 2 by norm_num [factor,Nat.choose_self],←mul_assoc]
  have hz' : 0 < Z := by linarith
  have hb : Z⁻¹ ≤ 1/8 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    (by positivity)

theorem fix_quota (F : Finset (Point n)) (m : ℕ) (hb : 0 ≤ b) (hh : (F.card:ℝ) ≤ m+b) :
    ∃ G ⊆ F, G.card ≤ m ∧ ((F \ G).card:ℝ) ≤ b := by
  obtain ⟨G,hG,hc⟩ := exists_subset_card_eq (min_le_left F.card m)
  refine ⟨G,hG,by omega,?_⟩
  rw [card_sdiff_of_subset hG,Nat.cast_sub (card_le_card hG),hc,Nat.cast_min]
  rcases le_total (F.card:ℝ) (m:ℝ) with h|h
  · rw [min_eq_left h,sub_self]; exact hb
  rw [min_eq_right h];linarith

end
end Typical.Survival
