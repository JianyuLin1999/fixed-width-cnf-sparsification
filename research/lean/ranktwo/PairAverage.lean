import PairCharges
import QuotaProductLaw

/-!
# Integrating one row at a time against the independent product law
-/
namespace Flagship.Containers.Routing.Pair
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {I J : Type*} {L : Finset I} {R : Finset J}
variable {a : I → ℝ} {b c : J → ℝ} {u : I → J → ℝ} {p : I → J → Prop} {t : ℝ}

open Profile

/-- Each column sees the sum of the intensities charged to it. The bound
also holds with unequal costs for different columns. -/
theorem average [DecidableEq I] (ht : 0 < t) (ha : ∀ i ∈ L, 0 < a i)
    (hb : ∀ j ∈ R, 0 ≤ b j) (hc : ∀ j ∈ R, 0 ≤ c j)
    (hu : Charges L R (fun i => t*a i) b p u) :
    mean L a t (tilt R p b c) ≤
      Real.exp (-(∑ j ∈ R, b j * F (∑ i ∈ L, u i j) (c j))) := by
  induction L using Finset.induction_on generalizing c with
  | empty => simp [mean,Profile.line,tilt,touch]
  | @insert i L hi ih =>
    have ha' (k : I) (hk : k ∈ L) := ha k (mem_insert_of_mem hk)
    have hu' : Charges L R (fun k => t*a k) b p u :=
      fun k hk => hu k (mem_insert_of_mem hk)
    have hp := mul_pos ht (ha i (mem_insert_self _ _))
    let d (j : J) := if p i j then 0 else c j
    have hd (j : J) (hj : j ∈ R) : 0 ≤ d j := by
      unfold d
      split
      · exact le_rfl
      · exact hc j hj
    have hv (j : J) (hj : j ∈ R) : 0 ≤ ∑ k ∈ L, u k j :=
      sum_nonneg fun k hk => (hu' k hk).1 j hj
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hu i (mem_insert_self _ _)
    rw [insert_mean hi]
    simp only [tilt_step,Profile.times,sum_insert hi]
    have shift (j : J) := add_comm (u i j) (∑ k ∈ L, u k j)
    simp_rw [shift]
    apply le_trans _ (mixture hp hb h₁ h₂ h₃ hv hc (p i) h₄)
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (ih ha' hc hu') (Real.exp_pos _).le
    · exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (ih ha' hd hu') (Real.exp_pos _).le) (chance_nn hp.le)

end
end Flagship.Containers.Routing.Pair
