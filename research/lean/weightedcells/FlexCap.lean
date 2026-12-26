import FlexCommon

/-!
# Paying one unit per fingerprint vertex
-/
namespace Flagship.Containers.Routing.WeightedCells
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {ι : Type v}
variable {H : Graph V} {S C T W I J U A B F X : Finset V} {v : V}
variable {w d β a b : V → ℝ} {t x y z : ℝ} {r : ℕ}

omit [DecidableEq V] in
theorem compatible_one (ht : 0 < t) (hw : ∀ i, 0 ≤ w i)
    (hd : 0 < x) (hd' : x < 3)
    (hb : ∀ i, (3-x)*(t*w i) ≤ x*b i) :
    Compatible w (fun _ => x/3) (fun _ => 1) b t := by
  refine ⟨3/x,by positivity,fun i => ?_⟩
  constructor
  · rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    have hh := log_le_sub_one_of_pos (show 0 < 1-x/3 by linarith)
    linarith [mul_nonneg hd.le (mul_nonneg ht.le (hw i))]
  rw [div_mul_eq_mul_div,div_le_iff₀ hd]
  linarith only [hb i]

theorem bounded_card (hc : C ⊆ W)
    (hh : account (fun _ => 1) b T C ≤ account (fun _ => 1) b ∅ W) :
    (T.card : ℝ) ≤ ∑ v ∈ W \ C, b v := by
  simp only [account,sum_const,nsmul_eq_mul,mul_one,card_empty,Nat.cast_zero,zero_add] at hh
  linarith only [hh,sum_sdiff (f:=b) hc]

end
end Flagship.Containers.Routing.WeightedCells
