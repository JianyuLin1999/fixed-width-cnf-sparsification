import TilingCertificate

/-!
# A 43-piece partition on three blocks, and its product bound
-/
namespace Flagship.Binary.Multiplicity.Boxes
open Finset Function Rate
open scoped Classical
noncomputable section
variable {b t s n m i j k : ℕ} {u v : Fin t} {a d e : Fin b}
variable {w : Pattern t b} {A : Assignment (t*b)} {o : Option (Fin b)}
variable {ι κ : Type} {g : ι → Fin t → Cell b} {h : κ → Fin n → Cell b}
def c0 : Cell 4 := .point none
def c1 : Cell 4 := .point (some 0)
def c2 : Cell 4 := .point (some 1)
def c3 : Cell 4 := .point (some 2)
def c4 : Cell 4 := .point (some 3)
def c01 : Cell 4 := .arm 0 0
def c02 : Cell 4 := .arm 1 1
def c012 : Cell 4 := .arm 0 1
def c034 : Cell 4 := .arm 2 3

def gray : List (Box 3 4) := [
  ![c1,c1,c012], ![c1,c2,c012], ![c2,c1,c012], ![c2,c2,c012],
  ![c1,c012,c3], ![c1,c012,c4], ![c2,c012,c3], ![c2,c012,c4],
  ![c1,c3,c034], ![c1,c4,c034], ![c2,c3,c034], ![c2,c4,c034],
  ![c012,c3,c1], ![c012,c3,c2], ![c012,c4,c1], ![c012,c4,c2],
  ![c3,c3,c012], ![c3,c4,c012], ![c4,c3,c012], ![c4,c4,c012],
  ![c3,c034,c3], ![c3,c034,c4], ![c4,c034,c3], ![c4,c034,c4],
  ![c3,c1,c034], ![c3,c2,c034], ![c4,c1,c034], ![c4,c2,c034],
  ![c034,c1,c1], ![c034,c1,c2], ![c034,c2,c1], ![c034,c2,c2],
  ![c0,c1,c034], ![c0,c2,c034], ![c0,c3,c034], ![c0,c4,c034],
  ![c3,c0,c012], ![c4,c0,c012], ![c01,c0,c1], ![c1,c0,c02],
  ![c2,c0,c01], ![c02,c0,c2], ![c0,c0,c034]]

set_option maxHeartbeats 2000000 in
theorem gray_ok : verify 1 gray = true := by decide +kernel

theorem three : Tiled 3 4 1 ∧
    ∃ C : Fin 43 → CNF (3*4), Scheme C 1 ∧ Bounded C 1 :=
  certificate gray_ok

theorem chunks (t : ℕ) : 1 ∈ prices t 4 (t/3) := by
  simpa using (three.1.general t).partition

end
end Flagship.Binary.Multiplicity.Boxes
