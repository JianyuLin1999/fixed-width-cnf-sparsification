import WindowPrices

/-!
# Accounting for the new edges attached to a vertex

We use only an upper bound on pair intersections. In particular, no
simultaneous sampling of three-vertex neighborhoods is needed.
-/
namespace Typical.FirstWindow
open Finset Extensions Signal Induced Blocks Packing Profile Filter Links Face
open scoped Classical Topology
noncomputable section
variable {n : ℕ} {H R : Graph n 2} {U B S : Point n} {v w : Fin n}
variable {x z q : ℝ} {I : Finset (Graph n 2)} {F : Graph n 2 → Point n}

def occupied (H R : Graph n 2) (S : Point n) :=
  R ∩ S.biUnion (fun v => pairRow H {v})

def blocked (I : Finset (Graph n 2)) (F : Graph n 2 → Point n) (B : Point n) :=
  I.filter (fun R => ¬Disjoint (F R) B)

theorem blocked_card (hF : (↑I : Set (Graph n 2)).PairwiseDisjoint F) (B : Point n) :
    (blocked I F B).card ≤ B.card := by
  let J := blocked I F B
  let g := fun R => F R ∩ B
  have hs : J ⊆ I := filter_subset _ _
  have hg : (↑J : Set (Graph n 2)).PairwiseDisjoint g := by
    intro R hr Q hq h
    exact (hF (hs hr) (hs hq) h).mono inter_subset_left inter_subset_left
  have hb : J.biUnion g ⊆ B := biUnion_subset.mpr fun _ _ => inter_subset_right
  apply le_trans _ (card_le_card hb)
  rw [card_biUnion hg]
  have hne (R) (hr : R ∈ J) : 1 ≤ (g R).card := by
    obtain ⟨v,hv,hw⟩ := not_disjoint_iff.mp (mem_filter.mp hr).2
    exact card_pos.mpr ⟨v,mem_inter.mpr ⟨hv,hw⟩⟩
  simpa only [sum_const,smul_eq_mul,mul_one] using sum_le_sum hne

theorem edge_fraction (hx : 0 < x) (hx' : x ≤ 1) (hu : (U.card:ℝ) ≤ x*n) :
    ((edges n 2 U).card:ℝ) ≤ x^2*n.choose 2 := by
  rw [edges_card]
  by_cases h : 0 < U.card
  · have ht : (1:ℝ) ≤ U.card := by exact_mod_cast h
    have he := mul_le_mul hu (show (U.card:ℝ)-1 ≤ x*(n-1:ℝ) by linarith)
      (by linarith) (by positivity)
    linarith only [twice_choose U.card,he,
      congrArg (fun y : ℝ => x^2*y) (twice_choose n)]
  rw [Nat.eq_zero_of_not_pos h]
  norm_num
  positivity

theorem portion_inter :
    portion H R U v ∩ pairRow H {w} ⊆ edges n 2 U ∩ pairRow H {v,w} := by
  rw [show ({v,w} : Point n) = {v} ∪ {w} by simp,
    show pairRow H ({v} ∪ {w}) = pairRow H {v} ∩ pairRow H {w} by
      unfold pairRow; rw [nexts_union,edge_inter]]
  intro e he
  obtain ⟨he,hw⟩ := mem_inter.mp he
  obtain ⟨he,hv⟩ := mem_inter.mp he
  exact mem_inter.mpr ⟨(mem_inter.mp he).2,mem_inter.mpr ⟨hv,hw⟩⟩

theorem gain
    (h : z/4*n.choose 2 ≤ ((portion H R U v).card:ℝ))
    (hp : ∀ w ∈ S, ((portion H R U v ∩ pairRow H {w}).card:ℝ) ≤ q/16*n.choose 2) :
    ((occupied H R S).card:ℝ) + (z/4 - S.card*q/16)*n.choose 2 ≤
      ((occupied H R (insert v S)).card:ℝ) := by
  let A := occupied H R S
  let P := portion H R U v
  have hu : P ∪ A ⊆ occupied H R (insert v S) := by
    rw [occupied,biUnion_insert]
    apply union_subset
    · exact subset_inter (inter_subset_left.trans inter_subset_left)
        (inter_subset_right.trans subset_union_left)
    exact subset_inter inter_subset_left (inter_subset_right.trans subset_union_right)
  have hi : ((P ∩ A).card:ℝ) ≤ S.card * (q/16*n.choose 2) := by
    have hs : P ∩ A ⊆ P ∩ S.biUnion (fun w => pairRow H {w}) :=
      inter_subset_inter Subset.rfl inter_subset_right
    rw [inter_biUnion] at hs
    apply (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans
    rw [Nat.cast_sum]
    apply (sum_le_sum hp).trans_eq
    rw [sum_const,nsmul_eq_mul]
  have he := congrArg (fun a : ℕ => (a:ℝ)) (card_union_add_card_inter P A)
  push_cast at he
  change (A.card:ℝ) + _ ≤ _
  linarith only [hi,he,(Nat.cast_le (α:=ℝ)).mpr (card_le_card hu),h]

end
end Typical.FirstWindow
