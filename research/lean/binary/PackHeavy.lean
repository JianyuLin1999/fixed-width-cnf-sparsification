import PackBuckets

/-!
# Separate heavy targets before charging light ones
-/
namespace Flagship.Folded
open Finset Filter Function Polynomial
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w : ℕ}


variable {X V : Type*} {R : ℕ} {Y : X → Finset V}

theorem pack_joint [Fintype X] [DecidableEq V] (hr : 0 < R) (hn : 0 < n) (hs : ∑ x, (Y x).card ≤ n) :
    ∃ H : Finset X, H.card ≤ R ∧ ∃ B : Fin R → Finset V,
      (∀ i, R*(B i).card ≤ 2*n) ∧ ∀ T : Finset X, ∃ I : Finset (Fin R), I.card ≤ T.card ∧
        T.biUnion Y ⊆ H.biUnion Y ∪ I.biUnion B := by
  let _ : NeZero R := ⟨hr.ne'⟩
  let H := univ.filter fun x => n ≤ R*(Y x).card
  let S := univ \ H
  have hh : H.card ≤ R := by
    have hu : ∑ _ ∈ H, n ≤ ∑ x ∈ H, R*(Y x).card :=
      sum_le_sum fun _ hx => (mem_filter.mp hx).2
    rw [sum_const,smul_eq_mul,← mul_sum] at hu
    exact Nat.le_of_mul_le_mul_right
      (hu.trans (Nat.mul_le_mul_left _ ((sum_le_sum_of_subset (subset_univ _)).trans hs))) hn
  obtain ⟨B,_,hb,hc⟩ := pack_light hr
    ((sum_le_sum_of_subset (subset_univ S)).trans hs)
    (fun x hx => le_of_lt (lt_of_not_ge fun h =>
      (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,h⟩)))
  have hx : ∀ x, ∃ i, x ∉ H → Y x ⊆ B i := by
    intro x
    by_cases hx : x ∈ H
    · exact ⟨0,fun h => (h hx).elim⟩
    obtain ⟨i,hi⟩ := hc x (mem_sdiff.mpr ⟨mem_univ _,hx⟩)
    exact ⟨i,fun _ => hi⟩
  choose f hf using hx
  refine ⟨H,hh,B,hb,fun T => ⟨T.image f,card_image_le,?_⟩⟩
  intro v hv
  obtain ⟨x,hx,hv⟩ := mem_biUnion.mp hv
  by_cases hd : x ∈ H
  · exact mem_union_left _ (mem_biUnion.mpr ⟨x,hd,hv⟩)
  exact mem_union_right _ (mem_biUnion.mpr ⟨f x,mem_image_of_mem _ hx,hf x hd hv⟩)

theorem small_union [DecidableEq V] {B : Fin R → Finset V} {I : Finset (Fin R)}
    (hi : I.card ≤ K*d) (hb : ∀ i, R*(B i).card ≤ 2*(h*d)) (hr : 0 < R)
    (hR : t*(K*d)*(2*d) ≤ R) :
    t*(I.biUnion B).card ≤ h := by
  have ha := Nat.mul_le_mul_left R (show (I.biUnion B).card ≤ ∑ i ∈ I, (B i).card
    from card_biUnion_le)
  rw [mul_sum] at ha
  have hu : ∑ i ∈ I, R*(B i).card ≤ ∑ _ ∈ I, 2*(h*d) := sum_le_sum fun _ _ => hb _
  rw [sum_const,smul_eq_mul] at hu
  apply Nat.le_of_mul_le_mul_left _ hr
  calc
    R * (t*(I.biUnion B).card) = t * (R*(I.biUnion B).card) := by ring
    _ ≤ t * (K*d*(2*(h*d))) :=
      Nat.mul_le_mul_left _ ((ha.trans hu).trans (Nat.mul_le_mul_right _ hi))
    _ = t*(K*d)*(2*d)*h := by ring
    _ ≤ R*h := Nat.mul_le_mul_right _ hR


end
end Flagship.Folded
