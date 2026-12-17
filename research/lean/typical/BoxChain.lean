import FreshColumns

/-!
# Composition theorem for orthogonal rounds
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


namespace Stage
variable (M : Stage J U X) (N : Stage J V Y) {t z w : State}

theorem row_bill (t : State) :
    (prior J (U × V) t).E (fun x =>
      (M.law.iid (Grid J V)).E fun r => ∑ v, ((M.play (byRows x v) (r v)).card:ℝ))
      = slice J V * M.cost t := by
  have he (x : Picture J (U × V)) :
      (M.law.iid (Grid J V)).E (fun r => ∑ v, ((M.play (byRows x v) (r v)).card:ℝ)) =
      ∑ v, M.law.E (fun y => ((M.play (byRows x v) y).card:ℝ)) := by
    rw [Law.sum _ _ (fun v (r : Grid J V → X) => ((M.play (byRows x v) (r v)).card:ℝ))]
    exact sum_congr rfl fun v _ => Law.one (fun _ => M.law) v
      (fun y => ((M.play (byRows x v) y).card:ℝ))
  simp_rw [he]
  rw [Law.sum _ _ (fun v x => M.law.E (fun y => ((M.play (byRows x v) y).card:ℝ)))]
  trans ∑ _ : Grid J V, M.cost t
  · exact sum_congr rfl fun v _ => row_law t v (fun a =>
      M.law.E fun y => ((M.play a y).card:ℝ))
  simp only [sum_const,nsmul_eq_mul,card_univ,grid_size]

theorem col_bill (h : M.Runs t z c) :
    (prior J (U × V) t).E (fun x =>
      (M.law.iid (Grid J V)).E fun r => (N.law.iid (Grid J U)).E fun s =>
      ∑ u, ((N.play (M.col x r u) (s u)).card:ℝ)) = slice J U * N.cost z := by
  let F := fun u x r => N.law.E fun y => ((N.play (M.col x r u) y).card:ℝ)
  have he (x : Picture J (U × V)) (r : Grid J V → X) :
      (N.law.iid (Grid J U)).E (fun s => ∑ u, ((N.play (M.col x r u) (s u)).card:ℝ)) =
      ∑ u, F u x r := by
    rw [Law.sum _ _ (fun u (s : Grid J U → Y) => ((N.play (M.col x r u) (s u)).card:ℝ))]
    exact sum_congr rfl fun u _ => Law.one (fun _ => N.law) u
      (fun y => ((N.play (M.col x r u) y).card:ℝ))
  simp_rw [he]
  let ν := M.law.iid (Grid J V)
  conv_lhs =>
    arg 2; ext x; rw [Law.sum _ _ (fun u => F u x)]
  rw [Law.sum _ _ (fun u x => ν.E (F u x))]
  trans ∑ _ : Grid J U, N.cost z
  · exact sum_congr rfl fun u _ => M.independent h u
      (fun a => N.law.E fun y => ((N.play a y).card:ℝ))
  simp only [sum_const,nsmul_eq_mul,card_univ,grid_size]

theorem chain_bill (h : M.Runs t z c) :
    (M.chain N).cost t ≤ slice J V * M.cost t + slice J U * N.cost z := by
  rw [←M.row_bill t,←M.col_bill N h,←Law.plus]
  apply Law.mono
  intro x
  unfold chain
  rw [Law.pair,←Law.plus]
  apply Law.mono
  intro r
  rw [←Law.const (N.law.iid (Grid J U)) (∑ v, ((M.play (byRows x v) (r v)).card:ℝ)),←Law.plus]
  apply Law.mono
  intro s
  simp only [both,←Nat.cast_sum,←Nat.cast_add,Nat.cast_le]
  exact (card_union_le _ _).trans (Nat.add_le_add (horizontal_card _) (vertical_card _))

theorem compose (h : M.Runs t z c) (h' : N.Runs z w p) :
    (M.chain N).Runs t w (c+p) := by
  refine ⟨M.next_cell N h h', (M.chain_bill N h).trans ?_⟩
  have hx : slice J (U × V) = slice J U * slice J V := by simp [slice,mul_pow]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left h.2 (by unfold slice; positivity))
    (mul_le_mul_of_nonneg_left h'.2 (by unfold slice; positivity)))
  rw [hx]
  exact le_of_eq (by ring)

end Stage

end
end Typical.Boxes
