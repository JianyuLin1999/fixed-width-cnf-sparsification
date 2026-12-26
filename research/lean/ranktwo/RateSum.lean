import RateSelections
import RateTilt

/-!
# The partition sum gains all choices of a preceding word
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit.Design
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {n m : ℕ} {a b h k p t u x y z L C : ℝ}

variable {S : Finset (Fin n)} {i : Fin n} {X : Finset (Site n m)}

def activity (p a : ℝ) (m n : ℕ) := p*exp a/(m:ℝ)^n
def series (m : ℕ) (S : Finset (Fin n)) (p a : ℝ) :=
  ∑ X ∈ sets m S, activity p a m n ^ X.card

theorem sum_addWord (hi : ∀ j ∈ S, i < j) (hx : X ∈ sets m S) (a : ℝ) :
    (∑ Y ∈ addWord i X, a^Y.card) = (choices m (X.image Prod.fst)).card * a^(X.card+1) := by
  unfold addWord
  rw [sum_image (fun _ _ _ _ he => (words_unique hi hx hx he).1)]
  simp only [card_insert_of_notMem (first_new hi hx _),sum_const,nsmul_eq_mul]

theorem add_lower (hi : ∀ j ∈ S, i < j) (hx : X ∈ sets m S)
    (hm : 1 < m) (hp : 0 ≤ p) (a : ℝ) :
    p*exp a * activity p (a-charge m) m n ^ X.card ≤
      ∑ Y ∈ addWord i X, activity p a m n ^ Y.card := by
  rw [sum_addWord hi hx]
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  have hw : 0 ≤ activity p a m n := by unfold activity; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (choices_lower hm X) (pow_nonneg hw _))
  have he : activity p (a-charge m) m n = exp (-charge m)*activity p a m n := by
    unfold activity
    rw [sub_eq_add_neg,exp_add]
    ring
  rw [he,mul_pow,←exp_nat_mul,pow_succ,
    show X.card * -charge m = -(charge m*X.card) by ring]
  exact le_of_eq (by unfold activity; field_simp)

theorem series_insert (hi : ∀ j ∈ S, i < j) (hm : 1 < m) (hp : 0 ≤ p) (a : ℝ) :
    series m S p a + p*exp a * series m S p (a-charge m) ≤ series m (insert i S) p a := by
  let U := sets m S
  have hd : Disjoint U (U.biUnion (addWord i)) := by
    refine disjoint_left.mpr fun X hx hh => ?_
    obtain ⟨Y,_,hy⟩ := mem_biUnion.mp hh
    obtain ⟨f,_,rfl⟩ := mem_image.mp hy
    exact first_new hi hx f (mem_insert_self _ _)
  have hpw : (↑U : Set (Finset (Site n m))).PairwiseDisjoint (addWord i) := by
    intro X hx Y hy hne
    refine disjoint_left.mpr fun Z h₁ h₂ => ?_
    obtain ⟨_,_,rfl⟩ := mem_image.mp h₁
    obtain ⟨_,_,he⟩ := mem_image.mp h₂
    exact hne (words_unique hi hx hy he.symm).2
  have hs : U ∪ U.biUnion (addWord i) ⊆ sets m (insert i S) := by
    intro X hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨ha,hb⟩ := mem_sets.mp hx
      exact mem_sets.mpr ⟨ha,fun x h => mem_insert_of_mem (hb x h)⟩
    obtain ⟨Y,hy,hx⟩ := mem_biUnion.mp hx
    obtain ⟨_,hf,rfl⟩ := mem_image.mp hx
    exact extend hi hy hf
  have hw : 0 ≤ activity p a m n := by unfold activity; positivity
  unfold series
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => pow_nonneg hw _))
  rw [sum_union hd,sum_biUnion hpw,mul_sum]
  exact add_le_add le_rfl (sum_le_sum fun _ hx => add_lower hi hx hm hp a)

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit.Design
