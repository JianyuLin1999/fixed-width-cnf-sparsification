import ExactBinary

/-!
# A dictionary of sides fixed before any input bits are inspected
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
open Real Color Flagship.Projected Flagship.Grouping
variable [Fintype J] [DecidableEq J] [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X]
variable {P : ℝ}

def incidence (B : Book X) := ∑ S ∈ B, S.card

def Describes (B : Book (Fin n)) (D : System (Fin n)) (x : Edge n k → Bool) :=
  Based D B k ∧ ∀ y, passesAll D y ↔ Sat (formula x) y

def Factors (B : Book (Fin n)) (L P : ℝ) (x : Edge n k → Bool) :=
  ∃ D, Describes B D x ∧ ((D.card:ℝ) + (incidence B:ℝ))*L ≤ P*n.choose k

omit [Fintype X] in
theorem guards_cost (B : Book X) : (guards B).card ≤ incidence B := by
  unfold guards
  refine card_biUnion_le.trans ((sum_le_sum (g:=fun S : B => S.val.card)
    (fun _ _ => card_image_le)).trans ?_)
  exact (sum_attach B Finset.card).le

omit [Fintype X] [DecidableEq X] in
theorem inc_bound {B : Book X} (h : thinBook B m) : incidence B ≤ B.card*m := by
  simpa [incidence] using sum_le_sum (s:=B) (g:=fun _ => m) (fun _ hS => h _ hS)

theorem factor_lower {x : Edge n k → Bool} (hk : 2 ≤ k) {B : Book (Fin n)}
    (hf : Factors B (k*L) P x) (hb : B.card ≤ b) (hL : 0 ≤ L) :
    Low b k L P x := by
  obtain ⟨D,⟨hD,he⟩,hd⟩ := hf
  let F := guards B ∪ topLayer B D
  have hc : F.card ≤ D.card + incidence B := by
    rw [add_comm]
    exact (card_union_le _ _).trans (Nat.add_le_add (guards_cost _) card_image_le)
  refine ⟨B,F,binary_width hD hk,(card_le_univ _).trans (by simpa),
    Set.ext (fun y => (binary_ok hD y).trans (he y)),?_⟩
  rw [same_price]
  rw [←Nat.cast_add] at hd
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity : 0 ≤ (k:ℝ)*L)).trans hd

variable (f : (Fin d × U) ↪ Fin n) (R : Rule (Fin k) U)
theorem master_bound [Nonempty U] :
    (masterBook f R).card ≤ wires n d R ∧ incidence (masterBook f R) ≤ wires n d R := by
  have h : (masterBook f R).card * Fintype.card U ≤ wires n d R :=
    Nat.mul_le_mul_right _ (master_card f R)
  exact ⟨(Nat.le_mul_of_pos_right _ Fintype.card_pos).trans h,
    (inc_bound (master_thin f R)).trans h⟩

theorem finite_factors [Nonempty U] (μ : Law Bool)
    (hP : (μ.iid _).E (fun x => (↑(R.play x).card:ℝ)) ≤ (P/L)*slice (Fin k) U)
    (hp : 0 ≤ P) (hL : 0 < L) (he : 0 < η) (ht : 0 < t) (ho : t ≤ 1) (hh : t*P ≤ η/2)
    (hs : ((spareEdges f k).card + 4*(wires n d R:ℝ))*L ≤ η*n.choose k) :
    (μ.iid _).Pr (fun x : Edge n k → Bool => ¬Factors (masterBook f R) L (P+2*η) x) ≤
      exp (-((d.choose k:ℝ)*(t*η/2))/L) := by
  apply le_trans _ (tile_tail f R μ hP hL ht ho hh)
  apply Law.pr_le
  intro x hx
  by_contra! h
  apply hx
  refine ⟨masterTests f R x,⟨master_based f R x,master_ok f R x⟩,?_⟩
  rw [←mul_div_assoc,le_div_iff₀ hL] at h
  have hvol : (d.choose k:ℝ) * slice (Fin k) U ≤ n.choose k :=
    le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _)) (total_volume f k).le
  have hd := Nat.cast_le (α:=ℝ) |>.mpr (tests_card f R x)
  rw [Nat.cast_add] at hd
  have ha := Nat.cast_le (α:=ℝ) |>.mpr (master_bound f R).2
  linarith [mul_le_mul_of_nonneg_right hvol (add_nonneg hp he.le),
    mul_le_mul_of_nonneg_right hd hL.le,mul_le_mul_of_nonneg_right ha hL.le,
    show 0 ≤ (wires n d R:ℝ)*L by positivity]

end
end Typical.Boxes
