import BoxPath

/-!
# A precomputed library for a low-density residue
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


def spares (U : Type) [Fintype U] (q : ℝ) :=
  univ.powerset.filter (fun S : Finset U => (S.card:ℝ) ≤ q * Fintype.card U)

omit [DecidableEq U] in
@[simp] theorem spare_mem {S : Finset U} : S ∈ spares U q ↔
    (S.card:ℝ) ≤ q * Fintype.card U := by simp [spares]

omit [DecidableEq U] in
theorem spares_count (hp : 0 < p) (ho : p ≤ 1) :
    ((spares U (p^2)).card:ℝ) ≤ exp (2*p*Fintype.card U) := by
  let D : ℝ := Fintype.card U
  have he : (spares U (p^2)).card * exp (-(p*D)) ≤ (1+p)^Fintype.card U := by
    rw [←nsmul_eq_mul,←sum_const]
    have hh : (1+p)^Fintype.card U = ∑ S ∈ (univ:Finset U).powerset, p^S.card := by
      simpa using prod_one_add (f:=fun _ : U => p) univ
    rw [hh]
    refine (sum_le_sum_of_subset_of_nonneg (s:=spares U (p^2)) ?_ ?_) |>.trans' ?_
    · exact filter_subset _ _
    · exact fun _ _ _ => by positivity
    apply sum_le_sum
    intro S hs
    rw [←exp_log hp,←exp_nat_mul,exp_log hp,exp_le_exp]
    have hx : (S.card:ℝ) ≤ p^2*D := spare_mem.mp hs
    have hl := log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [log_inv] at hl
    have hv : -(p*D) ≤ p^2*D*log p := by
      have hm := mul_le_mul_of_nonneg_left hl (show 0 ≤ p^2*D by unfold D; positivity)
      have h0 : p^2*D*p⁻¹ = p*D := by field_simp
      nlinarith [show 0 ≤ p^2*D by unfold D; positivity]
    exact hv.trans (mul_le_mul_of_nonpos_right hx (log_nonpos hp.le ho))
  have hu := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1+p)
    (show 1+p ≤ exp p by linarith [add_one_le_exp p]) (Fintype.card U)
  rw [←exp_nat_mul] at hu
  apply le_of_mul_le_mul_right _ (exp_pos (-(p*D)))
  apply (he.trans hu).trans
  rw [←exp_add]
  unfold D
  exact le_of_eq (by congr 1;ring)

def line (x : Picture J U) (i : J) (v : Grid J U) :=
  univ.filter fun u => x (update v i u) = red

theorem line_mgf (t : State) (i : J) (v : Grid J U) :
    (prior J U t).E (fun x => exp (line x i v).card) ≤ exp (Fintype.card U * (t.p*exp 1)) := by
  have hi : Injective (fun u => update v i u) := by
    intro a b h
    simpa using congrFun h i
  have he := t.colors.restrict hi (fun a => exp (↑(univ.filter fun u => a u = red).card))
  change (prior J U t).E (fun x => exp (line x i v).card) = _ at he
  refine he.trans_le ?_
  have hc : t.colors.E (fun y => flag (y = red)) = t.p := by simp [State.average]
  simpa using Law.card_exp (I:=U) (L:=1) _ _ hc

theorem overflow {t : State} (i : J) (v : Grid J U)
    (ht : t.p*exp 1 ≤ q/2) :
    (prior J U t).E (fun x => flag (line x i v ∉ spares U q)) ≤ exp (-(q/2)*Fintype.card U) := by
  let D : ℝ := Fintype.card U
  apply le_of_mul_le_mul_right _ (exp_pos (q*D))
  rw [←Law.mul',←exp_add]
  apply le_trans _ ((line_mgf t i v).trans (exp_le_exp.mpr ?_))
  · apply Law.mono
    intro x
    by_cases h : line x i v ∈ spares U q
    · rw [no (not_not.mpr h),zero_mul];exact (exp_pos _).le
    rw [yes h,one_mul,exp_le_exp]
    exact (not_le.mp (mt spare_mem.mpr h)).le
  unfold D
  linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) (Fintype.card U))]

end
end Typical.Boxes
