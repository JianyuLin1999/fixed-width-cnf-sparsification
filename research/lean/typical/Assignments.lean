import Advance

/-!
# Maximal disjoint assignments

We maximize over a finite set of assignments. Thus the abstract one-step
lemma suffices without constructing an order or a grid of stages.
-/
namespace Typical.FirstWindow
open Finset Extensions Signal Induced Blocks Packing Profile Filter Links Face
open scoped Classical Topology
noncomputable section
variable {n : ℕ} {H R : Graph n 2} {x z q : ℝ} {v : Fin n}
variable {I : Finset (Graph n 2)} {F : Graph n 2 → Point n}
variable {P : Graph n 2 → Point n → Prop}

structure Valid (I : Finset (Graph n 2)) (P : Graph n 2 → Point n → Prop)
    (F : Graph n 2 → Point n) : Prop where
  apart : (↑I : Set (Graph n 2)).PairwiseDisjoint F
  property : ∀ R ∈ I, P R (F R)

def put (F : Graph n 2 → Point n) (R : Graph n 2) (v : Fin n) :=
  fun Q => if Q = R then insert v (F Q) else F Q

theorem add_valid (h : Valid I P F) (hv : v ∉ I.biUnion F) (hp : P R (insert v (F R))) :
    Valid I P (put F R v) := by
  refine ⟨?_,?_⟩
  · intro S hs T ht hn
    have hs' : v ∉ F S := fun h' => hv (mem_biUnion.mpr ⟨S,hs,h'⟩)
    have ht' : v ∉ F T := fun h' => hv (mem_biUnion.mpr ⟨T,ht,h'⟩)
    have hd := h.apart hs ht hn
    change Disjoint (put F R v S) (put F R v T)
    unfold put
    split_ifs with e e' e'
    · exact (hn (e.trans e'.symm)).elim
    · exact disjoint_insert_left.mpr ⟨ht',hd⟩
    · exact disjoint_insert_right.mpr ⟨hs',hd⟩
    exact hd
  intro Q hq
  unfold put
  split
  · subst Q
    exact hp
  exact h.property Q hq

theorem put_more (hr : R ∈ I) (hv : v ∉ I.biUnion F) :
    (I.biUnion F).card < (I.biUnion (put F R v)).card := by
  apply card_lt_card
  refine ⟨?_,fun h => hv (h (mem_biUnion.mpr ⟨R,hr,?_⟩))⟩
  · intro w hw
    obtain ⟨Q,hq,hw⟩ := mem_biUnion.mp hw
    refine mem_biUnion.mpr ⟨Q,hq,?_⟩
    unfold put
    split
    · exact mem_insert_of_mem hw
    exact hw
  simp [put]

theorem saturate (hp : Valid I P F) (ha : Advance H I x z q)
    (hstep : ∀ R ∈ I, ∀ S : Point n, P R S → ∀ v ∉ S,
      ((occupied H R S).card:ℝ) + (z/4 - S.card*q/16)*n.choose 2 ≤
        ((occupied H R (insert v S)).card:ℝ) → P R (insert v S)) :
    ∃ G, Valid I P G ∧ (n:ℝ) ≤ (I.biUnion G).card + x*n := by
  let C := (univ : Finset (Graph n 2 → Point n)).filter (Valid I P)
  obtain ⟨G,hG,hmax⟩ := exists_max_image C (fun G => (I.biUnion G).card)
    ⟨F,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
  have hg := (mem_filter.mp hG).2
  refine ⟨G,hg,le_of_not_gt ?_⟩
  intro ht
  obtain ⟨R,hr,v,hv,hw⟩ := ha G hg.apart ht
  have hn : v ∉ G R := fun hv' => hv (mem_biUnion.mpr ⟨R,hr,hv'⟩)
  have hh := hstep R hr _ (hg.property R hr) v hn hw
  exact (put_more hr hv).not_ge (hmax _ (mem_filter.mpr ⟨mem_univ _,add_valid hg hv hh⟩))

end
end Typical.FirstWindow
