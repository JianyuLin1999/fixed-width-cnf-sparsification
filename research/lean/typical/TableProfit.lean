import BoxRound

/-!
# Expected gain after charging every selected box for its description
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


def wage (k s : ℕ) (t : State) (η : ℝ) :=
  (t.θ-2*η) * (s:ℝ)^k

def odds (t : State) (η u : ℝ) (A : Table J s b m)
    (x : Grid J (Site s m) → Color) (i : Idx J b) := u * t.score (cells (box A i)) η x

omit [NeZero b] [NeZero m] in
theorem expected_loss (A : Table J s b m) (u : ℝ) :
    (t.colors.iid _).E (fun x => loss (fun i => cells (box A i)) (odds t η u A x))
    = u^2 * collision t η A := by
  let F := fun i j (x : Grid J (Site s m) → Color) => odds t η u A x i * odds t η u A x j *
    (↑(cells (box A i) ∩ cells (box A j)).card:ℝ)
  unfold loss collision
  rw [Law.sum _ _ (fun i x => ∑ j ∈ univ.erase i, F i j x),mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Law.sum _ _ (F i),mul_sum]
  apply sum_congr rfl
  intro j _
  unfold F cross odds
  rw [←Law.mul,←Law.mul]
  apply Law.eq
  intro x
  ring

omit [NeZero b] [NeZero m] in
theorem expected_value (A : Table J s b m) {u : ℝ} (hu : 0 ≤ u)
    (hp : 0 < η) (hr : 2*η ≤ t.θ) (hd : 1 ≤ η^3 * (s:ℝ)^Fintype.card J) :
    (b:ℝ)^Fintype.card J * (u * (η*(s:ℝ)^Fintype.card J)) ≤
    (t.colors.iid _).E (fun x => ∑ i, odds t η u A x i *
      (fresh (cells (box A i)) x - wage (Fintype.card J) s t η)) := by
  rw [Law.sum _ _ (fun i x => odds t η u A x i * (fresh (cells (box A i)) x - wage _ s t η))]
  have hx : (↑(univ : Finset (Idx J b)).card:ℝ) = (b:ℝ)^Fintype.card J := by simp [Idx]
  rw [←hx,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro i _
  have he := t.spay (cells (box A i)) η hp (by simpa)
  rw [size_box,Nat.cast_pow] at he
  have hq : 0 ≤ wage (Fintype.card J) s t η := mul_nonneg (sub_nonneg.mpr hr) (by positivity)
  have hc := mul_le_of_le_one_left hq (t.smean (cells (box A i)) η)
  simp only [odds,mul_assoc u,mul_sub]
  rw [Law.minus,Law.mul,Law.mul,Law.mul',←mul_sub]
  apply mul_le_mul_of_nonneg_left _ hu
  unfold wage at *
  linarith

omit [NeZero b] [NeZero m] in
theorem strategy (A : Table J s b m) {u : ℝ} (hu : 0 ≤ u)
    (hp : 0 < η) (hr : 2*η ≤ t.θ) (hd : 1 ≤ η^3 * (s:ℝ)^Fintype.card J)
    (hx : u * exp (t.rate * ((t.θ+η)*(s:ℝ)^Fintype.card J)) ≤ 1) :
    ∃ D : (Grid J (Site s m) → Color) → Finset (Idx J b),
    (∀ x, good ((D x).biUnion fun i => cells (box A i)) x) ∧
    (b:ℝ)^Fintype.card J * (u * (η*(s:ℝ)^Fintype.card J)) - u^2 * collision t η A ≤
      (t.colors.iid _).E (fun x => earn (fun i => cells (box A i)) x (D x)
        - wage (Fintype.card J) s t η * (D x).card) := by
  have hf : ∀ x i, odds t η u A x i ≤ 1 := by
    intro x i
    apply le_trans (mul_le_mul_of_nonneg_left (t.smax (cells (box A i)) x η) hu)
    simpa
  have hg : ∀ x i, 0 < odds t η u A x i → good (cells (box A i)) x := by
    intro x i hi
    apply t.faithful (cells (box A i)) x η
    exact pos_of_mul_pos_right hi hu
  choose D hl hD using fun x => rounding (odds t η u A x)
    (fun i => mul_nonneg hu (t.snn _ _ η)) (hf x) (fun i => cells (box A i)) x
    (wage (Fintype.card J) s t η) (hg x)
  refine ⟨D,hl,le_trans ?_ (Law.mono _ hD)⟩
  rw [Law.minus,expected_loss]
  exact sub_le_sub (expected_value t η A hu hp hr hd) (le_refl _)

end
end Typical.Boxes
