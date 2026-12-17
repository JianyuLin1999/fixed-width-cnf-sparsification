import BoxShift

/-!
# Exact calibration of the progress and cost of a round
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

omit [DecidableEq U] [Nonempty U] in
theorem grid_size : (Fintype.card (Grid J U):ℝ) = slice J U := by
  simp [Grid,slice]

omit [DecidableEq U] [DecidableEq J] in
theorem slice_pos : 0 < slice J U := by unfold slice; positivity

section
variable {B : Book U} {P : Picture J U → Pack J U}
variable (hf : ∀ x, Fits (P x) B) (hv : ∀ x, good (paint (P x)) x)

theorem balanced_price (t : State) :
    (balanced B P hf hv).cost t ≤ (prior J U t).E (fun x => ↑(P x).card) := by
  unfold Stage.cost
  change (prior J U t).E (fun x => (Law.flat _).E fun z =>
    (↑(roll z (P (shift x z))).card:ℝ)) ≤ _
  rw [Law.swap]
  apply Law.le
  intro z
  rw [←shift_law t z (fun x => ↑(P x).card)]
  exact Law.mono _ fun _ => Nat.cast_le.mpr card_image_le

theorem balanced_hit (t : State) (v : Grid J U) :
    (balanced B P hf hv).hit t v * slice J U = (prior J U t).E (fun x => gain (P x) x) := by
  let f := fun v (x : Picture J U) => flag (v ∈ paint (P x)) * flag (x v = red)
  let H := fun v => (prior J U t).E (f v)
  have he : (balanced B P hf hv).hit t v = (Law.flat _).E fun z => H (rot v z) := by
    unfold Stage.hit
    rw [Law.swap]
    refine Law.eq _ fun z => ?_
    rw [rot_comm v z]
    unfold H
    rw [←shift_law t z (f (rot z v))]
    refine Law.eq _ fun x => ?_
    change flag (v ∈ paint (roll z (P (shift x z)))) * _ = _
    rw [flag_ext (paint_roll _ _ _)]
    simp [f,shift]
  rw [he,Law.uniform]
  change _ = (prior J U t).E (fun x => ∑ i, f i x)
  rw [Law.sum _ _ f]
  change (Law.flat _).E H * _ = ∑ i, H i
  rw [Law.E]
  simp only [Law.flat,←mul_sum,grid_size]
  have hn : slice J U ≠ 0 := slice_pos.ne'
  rw [mul_comm,←mul_assoc,mul_inv_cancel₀ hn,one_mul]
end

namespace Stage
variable (M : Stage J U X) (hp : 0 ≤ p) (ho : p ≤ 1)
include hp ho

def thin (M : Stage J U X) (hp : 0 ≤ p) (ho : p ≤ 1) : Stage J U (Bool × X) where
  book := M.book
  law := (Law.coin p hp ho).prod M.law
  play x z := if z.1 then M.play x z.2 else ∅
  has x z := by
    split
    · exact M.has _ _
    · intro A ha; simp at ha
  valid x z := by
    split
    · exact M.valid _ _
    intro v hv
    simp [paint] at hv

omit [Nonempty U] in
theorem thin_cost (t : State) : (M.thin hp ho).cost t = p * M.cost t := by
  unfold cost
  rw [←Law.mul]
  apply Law.eq
  intro x
  simp [thin,Law.pair,Law.toss]

omit [Nonempty U] in
theorem thin_hit (t : State) (v : Grid J U) : (M.thin hp ho).hit t v = p * M.hit t v := by
  unfold hit
  rw [←Law.mul]
  apply Law.eq
  intro x
  simp [thin,Law.pair,Law.toss,paint]

end Stage

end
end Typical.Boxes
