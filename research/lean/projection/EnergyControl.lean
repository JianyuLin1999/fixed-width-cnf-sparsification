import FiberEnergy

/-!
# Simultaneous comparison of fiber counts with the tilted local law
-/
namespace Robust
open Finset
open scoped Classical
noncomputable section
variable {E X Y L R : Type} [DecidableEq E]
  {P : Side X L} {Q : Side Y R} {q m a b ρ η : ℝ}

theorem quad (F : Finset X) (w f : X → ℝ) (hw : ∀ x ∈ F, 0 < w x) :
    (∑ x ∈ F, f x)^2 ≤ (∑ x ∈ F, w x)*(∑ x ∈ F, f x^2 / w x) := by
  by_cases h : F.Nonempty
  · rw [mul_comm]
    exact (div_le_iff₀ (sum_pos hw h)).mp (sq_sum_div_le_sum_sq_div F f hw)
  simp [not_nonempty_iff_eq_empty.mp h]

theorem partial_control (f : X → Y → Finset E) (H : Finset E)
    {T : Finset X} (ht : T ⊆ P.base) (hb : 0 ≤ b)
    (hu : (∑ x ∈ T, P.weight q m x) ≤ b*P.norm) :
    (∑ x ∈ T, number Q.base (f x) H)^2 ≤ b*energy P Q f q m H := by
  apply (quad T _ _ (fun x _ => P.weight_pos q m x)).trans
  rw [energy,← mul_assoc]
  refine mul_le_mul hu ?_ ?_ (mul_nonneg hb P.norm_nn)
  · exact sum_le_sum_of_subset_of_nonneg ht
      (fun x _ _ => div_nonneg (sq_nonneg _) (P.weight_pos q m x).le)
  exact sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (P.weight_pos q m x).le

theorem full_control (hq : P.Regular q m a) (ha : 0 ≤ a)
    (f : X → Y → Finset E) (H : Finset E) :
    (∑ x ∈ P.base, number Q.base (f x) H)^2 ≤ a*energy P Q f q m H :=
  partial_control f H Subset.rfl ha hq.total

theorem few_control [Fintype L] (hp : P.Base m) (hc : P.Covers q m b ρ η) (hb : 0 ≤ b)
    (f : X → Y → Finset E) (H : Finset E) {U : Finset L} (hu : ¬thin ρ U) :
    (∑ x ∈ P.base with hits (P.label x) U ≤ η, number Q.base (f x) H)^2 ≤
      b*energy P Q f q m H := by
  apply partial_control f H (filter_subset _ _) hb
  refine (sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => (P.weight_pos q m x).le)).trans (hc U hu)
  intro x hx
  obtain ⟨hx,hh⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,(Nat.cast_le.mpr (card_le_card
    (inter_subset_inter (hp.sub _ hx) Subset.rfl))).trans hh⟩

theorem row_count (T : Finset X) (F : Finset Y) (f : X → Y → Finset E) (H : Finset E) :
    number (T ×ˢ F) (fun p => f p.1 p.2) H = ∑ x ∈ T, number F (f x) H := by
  simp only [number,survivors,card_filter,Nat.cast_sum,sum_product]

theorem column_count (T : Finset X) (F : Finset Y) (f : X → Y → Finset E) (H : Finset E) :
    number (T ×ˢ F) (fun p => f p.1 p.2) H = ∑ y ∈ F, number T (fun x => f x y) H := by
  simp only [number,survivors,card_filter,Nat.cast_sum,sum_product]
  rw [sum_comm]

end
end Robust
