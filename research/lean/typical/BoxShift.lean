import BoxTransport

/-!
# Translating a fixed procedure to equalize all cell marginals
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
variable [Nonempty U]
open scoped Fin.CommRing

def turn (z : U) : U ≃ U :=
  let e := Fintype.equivFin U
  have : NeZero (Fintype.card U) := ⟨Fintype.card_ne_zero⟩
  e.trans ((Equiv.addLeft (e z)).trans e.symm)

omit [DecidableEq U] in
theorem turn_comm (z v : U) : turn z v = turn v z := by
  have : NeZero (Fintype.card U) := ⟨Fintype.card_ne_zero⟩
  simp [turn,add_comm]

def rot (z : Grid J U) : Grid J U ≃ Grid J U :=
  Equiv.piCongrRight fun j => turn (z j)

omit [DecidableEq U] [DecidableEq J] [Fintype J] in
theorem rot_comm (z v : Grid J U) : rot z v = rot v z := by
  exact funext fun j => turn_comm (z j) (v j)

def unroll (z : Grid J U) (A : Rect J U) : Rect J U :=
  fun j => (A j).image (turn (z j)).symm

def scroll (B : Book U) : Book U :=
  univ.biUnion (fun z : U => B.image (fun S => S.image (turn z).symm))

def roll (z : Grid J U) (P : Pack J U) : Pack J U :=
  P.image (unroll z)

omit [DecidableEq J] [Fintype J] in
theorem scroll_le (B : Book U) : (scroll B).card ≤ Fintype.card U * B.card := by
  unfold scroll
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _ : U, B.card := sum_le_sum (fun _ _ => card_image_le)
    _ = _ := by simp

omit [DecidableEq J] in
theorem fits_roll {B : Book U} {P : Pack J U} (h : Fits P B) (z : Grid J U) :
    Fits (roll z P) (scroll B) := by
  intro A ha j
  obtain ⟨D,hd,rfl⟩ := mem_image.mp ha
  exact mem_biUnion.mpr ⟨z j,mem_univ _,mem_image_of_mem _ (h D hd j)⟩

theorem paint_roll (P : Pack J U) (z v : Grid J U) :
    v ∈ paint (roll z P) ↔ rot z v ∈ paint P := by
  have he : ∀ A, v ∈ cells (unroll z A) ↔ rot z v ∈ cells A := by
    intro A
    simp only [mem_cells,unroll,mem_image]
    apply forall_congr'
    intro j
    exact ⟨fun ⟨w,hw,h⟩ => by change turn (z j) (v j) ∈ A j;rw [←(turn (z j)).symm_apply_eq.mp h];exact hw,
      fun h => ⟨turn (z j) (v j),h,(turn (z j)).symm_apply_apply _⟩⟩
  simp [paint,roll,he,-mem_cells]

def shift (x : Picture J U) (z : Grid J U) : Picture J U :=
  fun v => x ((rot z).symm v)

theorem shift_law (t : State) (z : Grid J U) :
    (prior J U t).Carries (fun x => shift x z) (prior J U t) :=
  t.colors.shuffled (rot z).symm

def balanced (B : Book U) (P : Picture J U → Pack J U)
    (hf : ∀ x, Fits (P x) B) (hv : ∀ x, good (paint (P x)) x) :
    Stage J U (Grid J U) where
  book := scroll B
  law := Law.flat _
  play x z := roll z (P (shift x z))
  has _ z := fits_roll (hf _) z
  valid x z v h := by
    have he := hv (shift x z) _ ((paint_roll _ z v).mp h)
    simpa [shift] using he

end
end Typical.Boxes
