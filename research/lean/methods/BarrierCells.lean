import BarrierRange

/-!
# Bounds on individual sections of a possible continuation
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}

theorem mass_zero (h : ¬ Legal K S) (D : Finset V) (t : ℝ) :
    odds t ^ S.card * Sprinkle.Z K D t S = 0 := by rw [Z_zero h,mul_zero]

theorem cell_size (ha : Allows (family W D k s) (W ∪ D) X K) (hS : S ⊆ W)
    (hl : Legal K S) : S.card < k := by
  have hh := (clear.mp (ha S (hS.trans subset_union_left) hl)).1
  exact (card_le_card (subset_inter subset_union_right hS)).trans_lt hh

theorem restrictive (ha : Allows (family W D k s) (W ∪ D) X K)
    (hS : S ⊆ W) (hh : s < S.card ∨ s < (X ∩ W).card) (t u : ℝ) :
    Sprinkle.Z K D t S = Real.exp (D.card*(u-t)) * Sprinkle.Z K D u S := by
  apply just_empty
  intro Y hy hl
  have h₀ := (clear.mp (ha (S ∪ Y)
    (union_subset (hS.trans subset_union_left) (hy.trans subset_union_right)) hl)).2
  have h₁ : s < ((X ∪ (S ∪ Y)) ∩ W).card := by
    rcases hh with hs|hx
    · exact hs.trans_le (card_le_card (subset_inter
        (subset_union_left.trans subset_union_right) hS))
    · exact hx.trans_le (card_le_card (inter_subset_inter subset_union_left Subset.rfl))
  have hd := h₀.resolve_left (not_le.mpr h₁)
  exact eq_empty_of_forall_notMem (fun v hv =>
    disjoint_left.mp hd (mem_union_right _ (mem_union_right _ hv)) (hy hv))

theorem brief (g : Params W D k s p t)
    (ha : Allows (family W D k s) (W ∪ D) X K) (hS : S ⊆ W) :
    odds t ^ S.card * Sprinkle.Z K D t S ≤
    (12:ℝ)^k * (odds (p/4) ^ S.card * Sprinkle.Z K D (p/4) S) := by
  by_cases hl : Legal K S
  · have hu : 0 ≤ p/4 := by linarith [g.hp]
    rw [← mul_assoc]
    exact mul_le_mul (g.force (cell_size ha hS hl).le) (decay hu g.early _ _ _)
      (Z_nonneg g.positive.le _ _ _) (mul_nonneg (by positivity)
        (pow_nonneg (odds_nonneg hu) _))
  · rw [mass_zero hl,mass_zero hl,mul_zero]

theorem charged (g : Params W D k s p t)
    (ha : Allows (family W D k s) (W ∪ D) X K) (hS : S ⊆ W)
    (hh : s < S.card ∨ s < (X ∩ W).card) :
    odds t ^ S.card * Sprinkle.Z K D t S ≤
    (Real.exp (D.card*(p/4-t)) * (12:ℝ)^k) *
      (odds (p/4) ^ S.card * Sprinkle.Z K D (p/4) S) := by
  by_cases hl : Legal K S
  · have hu : 0 ≤ p/4 := by linarith [g.hp]
    rw [restrictive ha hS hh t (p/4)]
    apply le_trans (mul_le_mul_of_nonneg_right (g.force (cell_size ha hS hl).le)
      (mul_nonneg (by positivity) (Z_nonneg hu _ _ _)))
    exact le_of_eq (by ring)
  · rw [mass_zero hl,mass_zero hl,mul_zero]

end
end Flagship.Containers.Routing.RatioBound.Barrier
