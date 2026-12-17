import TileMeaning

/-!
# A shared side library for all choices of the macro groups
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
open Real Color Flagship.Projected Flagship.Grouping
variable [Fintype J] [DecidableEq J] [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X]
variable (f : (Fin d × U) ↪ Fin n)
variable (R : Rule (Fin k) U)

def masterBook : Book (Fin n) :=
  (univ.image (fun i => {i})) ∪ univ.biUnion fun a => R.book.image (relocate f a)

def masterTests (x : Edge n k → Bool) : System (Fin n) :=
  ((spareEdges f k).filter fun e => x e).image direct ∪ univ.biUnion (localTests f R x)

theorem master_ok (x : Edge n k → Bool) (y : Assignment (Fin n)) :
    passesAll (masterTests f R x) y ↔ Sat (formula x) y := by
  rw [exact_meaning]
  constructor
  · intro h e he
    by_cases hx : e ∈ spareEdges f k
    · apply (direct_ok e y).mp
      exact h _ (mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hx,he⟩)))
    have hm : e ∈ univ.image (uncurry (tile f)) :=
      by_contra fun h' => hx (mem_sdiff.mpr ⟨mem_univ _,h'⟩)
    obtain ⟨⟨a,v⟩,_,rfl⟩ := mem_image.mp hm
    exact (local_ok f R x a y).mp
      (fun _ ht => h _ (mem_union_right _ (mem_biUnion.mpr ⟨a,mem_univ _,ht⟩))) v he
  intro h T hT
  rcases mem_union.mp hT with hh|hh
  · obtain ⟨e,he,rfl⟩ := mem_image.mp hh
    exact (direct_ok e y).mpr (h e (mem_filter.mp he).2)
  obtain ⟨a,_,ha⟩ := mem_biUnion.mp hh
  exact (local_ok f R x a y).mpr (fun _ => h _) T ha

theorem master_based (x : Edge n k → Bool) : Based (masterTests f R x) (masterBook f R) k := by
  intro T hT
  rcases mem_union.mp hT with hh|hh
  · obtain ⟨e,_,rfl⟩ := mem_image.mp hh
    refine ⟨?_,card_image_le.trans (mem_powersetCard.mp e.property).2.le⟩
    intro S hS
    obtain ⟨i,_,rfl⟩ := mem_image.mp hS
    exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  obtain ⟨a,_,ha⟩ := mem_biUnion.mp hh
  obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
  refine ⟨?_,card_image_le.trans (by simp)⟩
  intro S hS
  obtain ⟨i,_,rfl⟩ := mem_image.mp hS
  exact mem_union_right _ (mem_biUnion.mpr ⟨slot a i,mem_univ _,
    mem_image_of_mem _ (R.has _ A hA i)⟩)

theorem master_thin [Nonempty U] : thinBook (masterBook f R) (Fintype.card U) := by
  intro S hS
  rcases mem_union.mp hS with h|h
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rw [card_singleton]
    exact Fintype.card_pos
  obtain ⟨a,_,ha⟩ := mem_biUnion.mp h
  obtain ⟨T,_,rfl⟩ := mem_image.mp ha
  exact card_image_le.trans (card_le_univ _)

theorem master_card : (masterBook f R).card ≤ n + d*R.book.card := by
  refine (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (by simp)) ?_)
  apply card_biUnion_le.trans
  trans ∑ _ : Fin d, R.book.card
  · exact sum_le_sum (fun _ _ => card_image_le)
  simp

def burden (x : Edge n k → Bool) :=
  ∑ a, (R.play (panel f x a)).card

theorem tests_card (x : Edge n k → Bool) :
    (masterTests f R x).card ≤ (spareEdges f k).card + burden f R x := by
  apply (card_union_le _ _).trans
  exact Nat.add_le_add (card_image_le.trans (card_filter_le _ _))
    (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))

def wires (n d : ℕ) (R : Rule (Fin k) U) := (n+d*R.book.card) * Fintype.card U

theorem master_realizes [Nonempty U] (hk : 2 ≤ k) (x : Edge n k → Bool) :
    Realizes (formula x) k (wires n d R)
      ((spareEdges f k).card + burden f R x + 4 * wires n d R) := by
  have h := compile_all (master_based f R x) (master_thin f R) Fintype.card_pos hk (master_ok f R x)
  have he : (masterBook f R).card * Fintype.card U ≤ wires n d R :=
    Nat.mul_le_mul_right _ (master_card f R)
  exact h.more he (Nat.add_le_add (tests_card f R x) (Nat.mul_le_mul_left 4 he))

end
end Typical.Boxes
