import HeredityBill

/-!
# An average estimate truncated only at the starting loss
-/
namespace Flagship.Containers.Routing.Sprinkle.Heredity
open Finset Function Fragments Reach Universality.Pivot
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S E F U T : Finset V}
variable {q p K x y t a δ b u c z M R : ℝ} {m k n r i h s l j d : ℕ}


def unpaid (H : Graph V) (W X : Finset V) (t M q : ℝ) (j s : ℕ) :=
  if D H W t X ≤ M then bill q (remain H (rare H W X t (cutoff j) s) X) else 0

theorem clipped_average (ht : 0 < t) (ht' : t ≤ 1) (hj : 6 ≤ j) (hk : j ≤ k)
    (hq : 0 ≤ q) (hu : q ≤ t) (ha : 512*q ≤ a)
    (hm : k-s = drops k j) (hd : 64*(M+4*k*j) ≤ 2^j) (hr : ranked H W k) :
    law W a (fun X => tilt H W t (4*j) X * unpaid H W X t M q j s) ≤
      ((1/2:ℝ)^k * (q/t)) * law W a (fun Y => tilt H W t (4*j) Y * D H W t Y) := by
  let b := (1/2:ℝ)^k * (q/t)
  have he : (fun Y => b * (tilt H W t (4*j) Y * D H W t Y)) =
      (fun Y => tilt H W t (4*j) Y * (b * D H W t Y)) := by funext;ring
  have hj' : 0 < j := by omega
  have ha' : 0 ≤ a := by linarith
  rw [←law_scale W a b,he,restrict_law hj',restrict_law hj']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have he' : ∑ X ∈ inputs H W, mass H W a t j X * unpaid H W X t M q j s =
      ∑ X ∈ below H W t M, mass H W a t j X * bill q (remain H (rare H W X t (cutoff j) s) X) := by
    simp only [unpaid,below,sum_filter,mul_ite,mul_zero]
  rw [he']
  refine (dispatch ht.le (by omega) hq ha (by omega : 2 ≤ k) hm hr M).trans ?_
  refine (sum_le_sum (s:=below H W t (M+4*k*j))
    (g:=fun Y => mass H W a t j Y * (b * D H W t Y)) (fun Y hy => ?_)).trans ?_
  · obtain ⟨hi,hl⟩ := mem_filter.mp hy
    exact invoice ht ht' hq hu ha' hj hk hm hr (mem_filter.mp hi).2 (by linarith)
  · refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Y hy _ => ?_
    have hp := mass_nn ha' ht.le H W Y j
    have hl := D_nn ht.le (mem_filter.mp hy).2 W
    unfold b; positivity

end
end Flagship.Containers.Routing.Sprinkle.Heredity
