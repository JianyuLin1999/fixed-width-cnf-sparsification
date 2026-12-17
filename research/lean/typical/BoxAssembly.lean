import BoxLines

/-!
# Assembling two stages with an additive side budget per vertex
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
open Real Color
variable [Fintype J] [DecidableEq J] [Fintype U] [Fintype V]
variable [DecidableEq U] [DecidableEq V] [Fintype X] [Fintype Y]


def joinBook (B : Book U) (C : Book V) : Book (U × V) :=
  (univ.biUnion fun v : V => B.image fun S => S.image (fun u => (u,v))) ∪
  (univ.biUnion fun u : U => C.image fun S => S.image (fun v => (u,v)))

theorem joinBook_card (B : Book U) (C : Book V) :
    (joinBook B C).card ≤ Fintype.card V * B.card + Fintype.card U * C.card := by
  apply (card_union_le _ _).trans
  apply Nat.add_le_add
  · apply card_biUnion_le.trans
    simpa using sum_le_sum (s:=univ) (g:=fun _ : V => B.card)
      (fun v _ => card_image_le (s:=B) (f:=fun S => S.image (fun u => (u,v))))
  apply card_biUnion_le.trans
  simpa using sum_le_sum (s:=univ) (g:=fun _ : U => C.card)
    (fun u _ => card_image_le (s:=C) (f:=fun S => S.image (fun v => (u,v))))

theorem fits_both {B : Book U} {C : Book V} (P : Grid J V → Pack J U) (Q : Grid J U → Pack J V)
    (hp : ∀ v, Fits (P v) B) (hq : ∀ u, Fits (Q u) C) :
    Fits (horizontal P ∪ vertical Q) (joinBook B C) := by
  intro A ha j
  rcases mem_union.mp ha with h|h
  · obtain ⟨v,_,hv⟩ := mem_biUnion.mp h
    obtain ⟨D,hd,rfl⟩ := mem_image.mp hv
    exact mem_union_left _ (mem_biUnion.mpr
      ⟨v j,mem_univ _,mem_image_of_mem _ (hp v D hd j)⟩)
  obtain ⟨u,_,hu⟩ := mem_biUnion.mp h
  obtain ⟨D,hd,rfl⟩ := mem_image.mp hu
  exact mem_union_right _ (mem_biUnion.mpr
    ⟨u j,mem_univ _,mem_image_of_mem _ (hq u D hd j)⟩)

omit [Fintype U] in
theorem paint_union {P Q : Pack J U} {v : Grid J U} :
    v ∈ paint (P ∪ Q) ↔ v ∈ paint P ∨ v ∈ paint Q := by
  simp only [paint,union_biUnion,mem_union]

namespace Stage
variable (M : Stage J U X) (N : Stage J V Y)

def col (x : Picture J (U × V)) (r : Grid J V → X) (u : Grid J U) (v : Grid J V) :=
  M.out (byRows x v) (r v) u

def both (x : Picture J (U × V)) (r : Grid J V → X) (s : Grid J U → Y) :=
  horizontal (fun v => M.play (byRows x v) (r v)) ∪
  vertical (fun u => N.play (M.col x r u) (s u))

omit [Fintype V] [Fintype U] [DecidableEq V] in
theorem col_white (x : Picture J (U × V)) (r : Grid J V → X) (w : Grid J (U × V))
    (hw : x w = white) : M.col x r (left w) (right w) = white := by
  have he : left w ∉ paint (M.play (byRows x (right w)) (r (right w))) :=
    fun h => M.valid _ _ _ h hw
  simp [col,out,revise,he,byRows,grid_eta,hw]

def chain : Stage J (U × V) ((Grid J V → X) × (Grid J U → Y)) where
  book := joinBook M.book N.book
  law := (M.law.iid _).prod (N.law.iid _)
  play x z := M.both N x z.1 z.2
  has x z := fits_both _ _ (fun _ => M.has _ _) (fun _ => N.has _ _)
  valid x z w h hw := by
    rcases paint_union.mp h with h|h
    · exact M.valid _ _ _ ((paint_rows _ w).mp h) hw
    exact N.valid _ _ _ ((paint_cols _ w).mp h) (M.col_white x z.1 w hw)

theorem chain_out (x : Picture J (U × V)) (r : Grid J V → X)
    (s : Grid J U → Y) (w : Grid J (U × V)) :
    (M.chain N).out x (r,s) w = N.out (M.col x r (left w)) (s (left w)) (right w) := by
  simp only [out,chain,both,revise,paint_union,paint_rows,paint_cols]
  unfold col out revise byRows
  simp only [grid_eta]
  split_ifs <;> tauto
end Stage

end
end Typical.Boxes
