import BinarySampling

/-!
# Point, pair and avoidance probabilities of a sparse random letter
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
open Typical.Boxes
variable {X Y I : Type} [Fintype X] [Fintype I]

variable [NeZero h]

abbrev Row (N h : ℕ) := Fin N → Fin h
abbrev Alphabet (h M : ℕ) := Fin M → Finset (Fin h)

def rowset (w : Row N h) := univ.image w

omit [NeZero h] in
theorem row_size (w : Row N h) : (rowset w).card ≤ N :=
  card_image_le.trans ((card_univ).trans (Fintype.card_fin _)).le

def urn (h : ℕ) [NeZero h] := Typical.Boxes.Law.flat (Fin h)
def draw (N h : ℕ) [NeZero h] := (urn h).iid (Fin N)

theorem check_one (i : Fin h) :
    (urn h).E (fun a => flag (a = i)) = 1/(h:ℝ) := by
  simp [Typical.Boxes.Law.E,urn,Typical.Boxes.Law.flat,flag]

theorem touch (i : Fin h) :
    (draw N h).E (fun w => flag (i ∈ rowset w)) ≤ (N:ℝ)/h := by
  refine le_trans ((draw N h).mono (g := fun w => ∑ j, flag (w j = i)) ?_) ?_
  · intro w
    by_cases hv : i ∈ rowset w
    · obtain ⟨j,hj,he⟩ := mem_image.mp hv
      have hu := single_le_sum (fun l (_ : l ∈ univ) => flag_nn (w l = i)) hj
      rwa [yes hv,← yes he]
    · rw [no hv]
      exact sum_nonneg fun _ _ => flag_nn _
  rw [Typical.Boxes.Law.sum _ _ (fun j (w : Row N h) => flag (w j = i))]
  have he : ∀ j : Fin N, (draw N h).E (fun w => flag (w j = i)) = 1/(h:ℝ) := fun j =>
    (Typical.Boxes.Law.one (fun _ : Fin N => urn h) j (fun x => flag (x=i))).trans (check_one i)
  simp only [he,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem two_points {i j : Fin h} (hne : i ≠ j) :
    (draw N h).E (fun w => flag (i ∈ rowset w ∧ j ∈ rowset w)) ≤ ((N:ℝ)/h)^2 := by
  let f := fun (z : Fin N × Fin N) (w : Row N h) =>
    flag (w z.1 = i) * flag (w z.2 = j)
  have hpos : ∀ z w, 0 ≤ f z w := fun _ _ => mul_nonneg (flag_nn _) (flag_nn _)
  refine le_trans ((draw N h).mono (g := fun w => ∑ z, f z w) ?_) ?_
  · intro w
    by_cases hv : i ∈ rowset w ∧ j ∈ rowset w
    · obtain ⟨a,_,ha⟩ := mem_image.mp hv.1
      obtain ⟨b,_,hb⟩ := mem_image.mp hv.2
      have hu := single_le_sum (fun z (_ : z ∈ univ) => hpos z w) (mem_univ (a,b))
      have he : f (a,b) w = 1 := by simp [f,ha,hb]
      rwa [yes hv,← he]
    · rw [no hv]
      exact sum_nonneg fun z _ => hpos z w
  rw [Typical.Boxes.Law.sum _ _ f]
  have hh : ∀ z, (draw N h).E (f z) ≤ (1/(h:ℝ))*(1/h) := by
    rintro ⟨a,b⟩
    by_cases ha : a = b
    · subst b
      apply Typical.Boxes.Law.le
      intro w
      by_cases he : w a = i
      · simp [f,he,hne]; positivity
      · simp [f,he]; positivity
    · exact le_of_eq ((Typical.Boxes.Law.two (fun _ : Fin N => urn h) ha (fun x => flag (x=i))
          (fun x => flag (x=j))).trans (congrArg₂ (· * ·) (check_one i) (check_one j)))
  refine le_trans (sum_le_sum fun z _ => hh z) ?_
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
  exact le_of_eq (by ring)

end
end Flagship.Binary
