import Subinteger

/-!
# Sampling an arbitrary prescribed family of small anchors

Only pairs of intersecting sets contribute to the variance. The
candidate family can depend on the dimension, but is fixed before
drawing the host.
-/
namespace Typical.Buckets
open Finset Extensions Signal Induced Links Filter Blocks Profile Tables Moments
open scoped Classical Topology
noncomputable section
variable {n m : ℕ} {H : Graph n 2} {X Y : Point n} {A : Finset (Point n)}

def density (m : ℕ) : ℝ := 1/2^(m.choose 2)
def hit (H : Graph n 2) (X : Point n) : ℝ := if edges n 2 X ⊆ H then 1 else 0
def dev (m : ℕ) (H : Graph n 2) (X : Point n) := hit H X-density m

theorem density_pos (m : ℕ) : 0 < density m := by unfold density; positivity

theorem first (hx : X.card = m) :
    ∑ H : Graph n 2, hit H X = space n 2*density m := by
  simp only [hit,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [show (univ.filter (fun H : Graph n 2 => edges n 2 X ⊆ H)) =
    Trials.hosts (edges n 2 X) from rfl,Trials.cast_card_hosts,edges_card,hx,density,space]
  ring

theorem independent (hx : X.card = m) (hy : Y.card = m) (h : Disjoint X Y) :
    ∑ H : Graph n 2, hit H X * hit H Y = space n 2*density m^2 := by
  have hf (H : Graph n 2) : hit H X * hit H Y =
      if edges n 2 X ∪ edges n 2 Y ⊆ H then (1:ℝ) else 0 := by
    simp only [hit,union_subset_iff]
    split_ifs <;> simp_all
  have he : Disjoint (edges n 2 X) (edges n 2 Y) := by
    rw [disjoint_iff_inter_eq_empty,← edge_inter,disjoint_iff_inter_eq_empty.mp h]
    apply card_eq_zero.mp
    rw [edges_card]
    simp
  simp_rw [hf]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,
    show (univ.filter (fun H : Graph n 2 => edges n 2 X ∪ edges n 2 Y ⊆ H)) =
      Trials.hosts (edges n 2 X ∪ edges n 2 Y) from rfl,
    Trials.cast_card_hosts,card_union_of_disjoint he,edges_card,edges_card,hx,hy,pow_add,
    density,space]
  ring

theorem cov (hx : X.card = m) (hy : Y.card = m) :
    ∑ H : Graph n 2, dev m H X * dev m H Y ≤
      if Disjoint X Y then 0 else space n 2 := by
  have hs : ∑ _H : Graph n 2, (1:ℝ) = space n 2 := by
    simp [space,Fintype.card_finset]
  split
  · rename_i hd
    simp only [dev,sub_mul,mul_sub,sum_sub_distrib,← mul_sum,← sum_mul,
      first hx,first hy,independent hx hy hd]
    have h' : (Fintype.card (Graph n 2):ℝ) = space n 2 := by simpa using hs
    rw [sum_const,nsmul_eq_mul,card_univ,h']
    exact le_of_eq (by ring)
  apply le_trans _ hs.le
  apply sum_le_sum
  intro H _
  have hp := density_pos m
  have hu : density m ≤ 1 := div_le_self one_pos.le (one_le_pow₀ (by norm_num))
  unfold dev hit
  split_ifs <;> nlinarith

theorem touches (hA : A ⊆ sets n (m+1)) (hx : X ∈ A) :
    (A.filter fun Y => ¬Disjoint X Y).card ≤ (m+1)*n^m := by
  let B := fun v => (sets n m).image (insert v)
  have hs : A.filter (fun Y => ¬Disjoint X Y) ⊆ X.biUnion B := by
    intro Y hy
    obtain ⟨hy,h⟩ := mem_filter.mp hy
    obtain ⟨v,hv,hw⟩ := not_disjoint_iff.mp h
    exact mem_biUnion.mpr ⟨v,hv,mem_image.mpr ⟨Y.erase v,mem_sets.mpr
      (by rw [card_erase_of_mem hw,mem_sets.mp (hA hy),Nat.add_sub_cancel]),insert_erase hw⟩⟩
  have hu (v) (_ : v ∈ X) : (B v).card ≤ n^m :=
    card_image_le.trans ((card_sets n m).le.trans (Nat.choose_le_pow _ _))
  apply ((card_le_card hs).trans card_biUnion_le).trans
  apply (sum_le_sum hu).trans_eq
  rw [sum_const,smul_eq_mul,mem_sets.mp (hA hx)]

end
end Typical.Buckets
