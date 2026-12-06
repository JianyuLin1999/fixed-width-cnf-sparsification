import SignedGeometry
import SignedLift

namespace ExplicitCNF.Signed
open Finset Phase9.LocalBarrier
open scoped Classical
variable {X F : Type*} [Field F] [DecidableEq X] [DecidableEq F]

noncomputable def rowPoints {k} (x : X ↪ F) (I : Finset X) (f : Fin k → F) : Finset (X×F) :=
  I.image (fun c => (c,(poly f).eval (x c)))

noncomputable def rowEvent [Fintype F] {k : ℕ} (x : X ↪ F) (K : Finset (Finset (X×F)))
    (I : Finset X) : Finset (Fin k → F) := univ.filter fun f => ¬ avoids K (rowPoints x I f)

theorem col_rowPoints {k} (x : X ↪ F) (I : Finset X) (f : Fin k → F) :
    (rowPoints x I f).image Prod.fst = I := by simp [rowPoints, image_image, Function.comp_def]

theorem size_rowPoints {k} (x : X ↪ F) (I : Finset X) (f : Fin k → F) :
    (rowPoints x I f).card = I.card :=
  card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)

theorem rowPoints_subset [Fintype X] {k} (x : X ↪ F) (I : Finset X) (f : Fin k → F) :
    rowPoints x I f ⊆ graph x f := by
  rintro v hv
  obtain ⟨c,_,rfl⟩ := mem_image.mp hv
  exact (mem_graph x f c _).2 rfl

end ExplicitCNF.Signed
