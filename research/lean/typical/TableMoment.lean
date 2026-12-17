import TablePairs

/-!
# Total overlap cost for an entire pre-chosen alphabet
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


def billK (k : ℕ) (t : State) := exp t.rate * exp 1 ^ k + (k:ℝ) * exp 1

theorem freq (i : Idx J b) (j : J) :
    (∑ h : Idx J b, flag (i j = h j)) = (b:ℝ)^Fintype.card J * (b:ℝ)⁻¹ := by
  have hn := Law.one (fun _ : J => Law.flat (Fin b)) j (fun v => flag (i j = v))
  simp only [Law.pi,Law.E,Law.flat,Fintype.card_fin,prod_const,card_univ,←mul_sum] at hn
  have hz : (∑ x : Fin b, flag (i j = x)) = 1 := by
    rw [sum_eq_single_of_mem (i j) (mem_univ _) (fun v _ he => no (Ne.symm he)),yes rfl]
  rw [hz,mul_one,inv_pow] at hn
  rw [←hn,mul_inv_cancel_left₀ (show (b:ℝ)^Fintype.card J ≠ 0 from pow_ne_zero _ (by exact_mod_cast NeZero.ne b))]

def collision (t : State) (η : ℝ) (A : Table J s b m) :=
  ∑ i : Idx J b, ∑ h ∈ univ.erase i, cross t η A i h

theorem moment (hs : 1 ≤ s) (ht : light (Fintype.card J) s m t)
    (hb : m ^ Fintype.card J ≤ b) :
    (trial J s b m).E (collision t η) ≤
      (b:ℝ)^Fintype.card J * ((b:ℝ)^Fintype.card J *
        (((s:ℝ)^Fintype.card J/(m:ℝ)^Fintype.card J) * billK (Fintype.card J) t)) := by
  let k := Fintype.card J
  let α := exp t.rate * ((s:ℝ)*(m:ℝ)⁻¹*exp 1)^k
  let β := (s:ℝ)^k * exp 1
  have ha : 0 ≤ α := by unfold α; positivity
  have hc : 0 ≤ β := by unfold β; positivity
  unfold collision
  rw [Law.sum _ _ (fun i A => ∑ h ∈ univ.erase i, cross t η A i h)]
  have hcard : (↑(univ : Finset (Idx J b)).card:ℝ) = (b:ℝ)^k := by
    simp [Idx,k]
  conv_rhs => lhs;rw [←hcard]
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro i _
  rw [Law.sum _ _ (fun h A => cross t η A i h)]
  trans ∑ h : Idx J b, (α + (∑ j, flag (i j = h j))*β)
  · refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (erase_subset i univ)
      (fun h _ _ => add_nonneg ha (mul_nonneg (sum_nonneg fun _ _ => flag_nn _) hc)))
    intro h hh
    by_cases he : ∀ j, i j ≠ h j
    · exact (separate t η i h he hs ht).trans
        (le_add_of_nonneg_right (mul_nonneg (sum_nonneg fun _ _ => flag_nn _) hc))
    obtain ⟨j,hj⟩ := not_forall.mp he
    have heq := not_not.mp hj
    have hc' : 1 ≤ ∑ j, flag (i j = h j) :=
      (yes heq).symm.trans_le (single_le_sum (f:=fun z => flag (i z = h z)) (fun _ _ => flag_nn _) (mem_univ j))
    exact (part t η i h (Ne.symm (mem_erase.mp hh).1) ht).trans
      ((le_mul_of_one_le_left hc hc').trans (le_add_of_nonneg_left ha))
  rw [sum_add_distrib,←sum_mul _ _ β,sum_comm]
  rw [card_univ] at hcard
  simp only [freq,sum_const,nsmul_eq_mul,hcard,card_univ]
  change (b:ℝ)^k * α + (k:ℝ)*((b:ℝ)^k * (b:ℝ)⁻¹)*β ≤
    (b:ℝ)^k * (((s:ℝ)^k / (m:ℝ)^k) * billK k t)
  have hinv : (b:ℝ)⁻¹ ≤ ((m:ℝ)^k)⁻¹ := by
    exact inv_anti₀ (show 0 < (m:ℝ)^k from pow_pos (by exact_mod_cast NeZero.pos m) _) (by exact_mod_cast hb)
  refine le_trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hinv (by positivity)) (Nat.cast_nonneg k)) hc) _) ?_
  unfold α β billK
  simp only [mul_pow,inv_pow,div_eq_mul_inv]
  exact le_of_eq (by ring)

end
end Typical.Boxes
