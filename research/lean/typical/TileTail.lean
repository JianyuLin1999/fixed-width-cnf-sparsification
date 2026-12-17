import BoxTail

/-!
# Exponential tails for all tiles together
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
open Real Color Flagship.Projected Flagship.Grouping
variable [Fintype J] [DecidableEq J] [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X]
variable (f : (Fin d × U) ↪ Fin n)
variable (R : Rule (Fin k) U) {P : ℝ}

def unitCost (x : Grid (Fin k) U → Bool) :=
  (↑(R.play x).card:ℝ) / slice (Fin k) U

theorem tile_tail [Nonempty U] (μ : Law Bool)
    (hP : (μ.iid _).E (fun x => (↑(R.play x).card:ℝ)) ≤ (P/L)*slice (Fin k) U)
    (hL : 0 < L) (ht : 0 < t) (ho : t ≤ 1) (hh : t*P ≤ η/2) :
    (μ.iid _).Pr (fun x =>
      ((d.choose k:ℝ)*slice (Fin k) U)*((P+η)/L) < (burden f R x:ℝ)) ≤
    exp (-((d.choose k:ℝ)*(t*η/2))/L) := by
  have hs : 0 < slice (Fin k) U := slice_pos
  have hv : (μ.iid _).E (unitCost R) ≤ P/L := by
    unfold unitCost
    simp only [div_eq_mul_inv,Law.mul']
    rw [←div_eq_mul_inv,div_le_iff₀ hs]
    exact hP
  have h₁ : ∀ x, unitCost R x ≤ 1 := by
    intro x
    rw [unitCost,div_le_iff₀ hs,one_mul,←grid_size]
    exact Nat.cast_le.mpr (R.cap x)
  have h₂ : ∀ x, 0 ≤ unitCost R x := fun x => by unfold unitCost; positivity
  have h := (μ.iid _).exp_tail (I:=Edge d k) (c:=(P+η)/L) (unitCost R) h₂ h₁ ht ho hv
  rw [edge_count] at h
  unfold Law.Pr at h
  rw [←panels f μ (fun x => flag ((d.choose k:ℝ)*((P+η)/L) < ∑ i, unitCost R (x i)))] at h
  refine le_trans ?_ (h.trans (exp_le_exp.mpr ?_))
  · apply Law.mono
    intro x
    apply flag_mono
    intro hx
    simp only [unitCost,←sum_div]
    rw [lt_div_iff₀ hs]
    change _ < (burden f R x:ℝ) at hx
    rw [burden,Nat.cast_sum] at hx
    rw [mul_right_comm]
    exact hx
  rw [←mul_div_assoc,←mul_div_assoc,←sub_div,←mul_div_assoc,←neg_mul]
  apply div_le_div_of_nonneg_right _ hL.le
  rw [neg_mul,←mul_neg]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith [mul_le_mul_of_nonneg_left hh ht.le]

def Success (a : ℕ) (L P : ℝ) (x : Edge n k → Bool) :=
  ∃ m : ℕ, (m:ℝ)*L ≤ P * n.choose k ∧ Realizes (formula x) k a m

theorem finite_upper [Nonempty U] (hk : 2 ≤ k) (μ : Law Bool)
    (hP : (μ.iid _).E (fun x => (↑(R.play x).card:ℝ)) ≤ (P/L)*slice (Fin k) U)
    (hp : 0 ≤ P) (hL : 0 < L) (he : 0 < η) (ht : 0 < t) (ho : t ≤ 1) (hh : t*P ≤ η/2)
    (ha : wires n d R ≤ b)
    (hs : ((spareEdges f k).card + 4*(wires n d R:ℝ))*L ≤ η*n.choose k) :
    (μ.iid _).Pr (fun x : Edge n k → Bool => ¬Success b L (P+2*η) x) ≤
      exp (-((d.choose k:ℝ)*(t*η/2))/L) := by
  apply le_trans _ (tile_tail f R μ hP hL ht ho hh)
  apply Law.pr_le
  intro x hx
  by_contra! h
  apply hx
  refine ⟨_,?_,(master_realizes f R hk x).more ha le_rfl⟩
  rw [←mul_div_assoc,le_div_iff₀ hL] at h
  have hvol : (d.choose k:ℝ) * slice (Fin k) U ≤ n.choose k :=
    le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _)) (total_volume f k).le
  push_cast
  linarith [mul_le_mul_of_nonneg_right hvol (add_nonneg hp he.le)]

end
end Typical.Boxes
