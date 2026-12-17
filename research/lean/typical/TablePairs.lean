import BoxSlots

/-!
# Expected collisions of two partially shared random rectangles
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
open Real Color
variable [Fintype J] [DecidableEq J] [Fintype U] [Fintype V]
variable [NeZero m] [NeZero b] (t : State) (η : ℝ)


def cross (t : State) (η : ℝ) (A : Table J s b m) (i h : Idx J b) :=
  ((cells (box A i) ∩ cells (box A h)).card:ℝ) *
  (t.colors.iid (Grid J (Site s m))).E (fun x =>
    t.score (cells (box A i)) η x * t.score (cells (box A h)) η x)

omit [NeZero b] [NeZero m] in
theorem cross_le (A : Table J s b m) (i h : Idx J b) :
    cross t η A i h ≤ (↑(∏ j, common (A j) (i j) (h j)):ℝ) *
      exp (t.rate * ↑(∏ j, common (A j) (i j) (h j))) := by
  unfold cross
  rw [←overlap]
  exact mul_le_mul_of_nonneg_left (t.coupled _ _ η) (by positivity)

def light (k s m : ℕ) (t : State) :=
  (s:ℝ) * ((m:ℝ)⁻¹ * exp (t.rate * (s:ℝ)^(k-1))) ≤ 1

omit [NeZero b] in
theorem part (i h : Idx J b) (hd : i ≠ h) (ht : light (Fintype.card J) s m t) :
    (trial J s b m).E (fun A => cross t η A i h) ≤
    (s:ℝ)^Fintype.card J * exp 1 := by
  obtain ⟨j,hj⟩ := not_forall.mp (mt funext hd)
  apply le_trans (Law.mono _ (fun A => (cross_le t η A i h).trans
    (partial_gap _ j t.lpos.le (fun _ => common_le _ _ _))))
  rw [Law.mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold trial Law.iid
  rw [Law.one _ j (fun A => exp (t.rate * (s:ℝ)^(Fintype.card J - 1) * common A (i j) (h j)))]
  exact (common_exp hj).trans (exp_le_exp.mpr ht)

omit [NeZero b] in
theorem separate (i h : Idx J b) (hd : ∀ j, i j ≠ h j)
    (hs : 1 ≤ s) (ht : light (Fintype.card J) s m t) :
    (trial J s b m).E (fun A => cross t η A i h) ≤
    exp t.rate * ((s:ℝ)*(m:ℝ)⁻¹*exp 1)^Fintype.card J := by
  apply le_trans (Law.mono _ (fun A => (cross_le t η A i h).trans
    (product_gap _ hs t.lpos.le (fun _ => common_le _ _ _))))
  rw [Law.mul]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  unfold trial Law.iid
  rw [Law.factors _ (fun j A => bump (t.rate * (s:ℝ)^(Fintype.card J-1))
    (common A (i j) (h j))),←card_univ,←prod_const]
  refine prod_le_prod (fun i _ => Law.pos _ (fun _ => bump_nn _ _)) fun j _ => ?_
  apply le_trans (common_bump (hd j))
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr ht) (by positivity)

end
end Typical.Boxes
