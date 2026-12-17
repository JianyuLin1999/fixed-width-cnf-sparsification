import SwitchLoss

/-!
# A summable error bound in the tilted measure
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

namespace Sprinkle
variable {f g₀ : Finset V → ℝ} {L K M : ℕ}

theorem average (ht : 0 < t) (ht' : t ≤ 1) (hj : 4 ≤ j) (hq : 0 ≤ q)
    (hu : 2*q ≤ t) (ha : 512*q ≤ a) (hk : 2 ≤ k)
    (hm : k-s = drops k j) (hn : W.card ≤ 2^j) (hr : ranked H W k) :
    law W a (fun X => tilt H W t (4*j) X *
        bill q (remain H (rare H W X t (cutoff j) s) X)) ≤
      ((1/2:ℝ)^k * (q/t)) * law W a (fun Y => tilt H W t (4*j) Y * D H W t Y) := by
  let b := (1/2:ℝ)^k * (q/t)
  have he : (fun Y => b * (tilt H W t (4*j) Y * D H W t Y)) =
      (fun Y => tilt H W t (4*j) Y * (b * D H W t Y)) := by funext;ring
  have hj' : 0 < j := by omega
  rw [←law_scale W a b,he,restrict_law hj',restrict_law hj']
  exact div_le_div_of_nonneg_right ((send_all ht.le hj hq ha hk hm hr).trans
    (sum_le_sum fun Y hy => report_bill ht ht' hq hu ha hk hm hn hr (mem_filter.mp hy).2))
      (by positivity)

theorem mean_transfer (ht : 0 ≤ t) (hm : 0 < m) (ha : 0 ≤ a)
    (hb : Based H W) (hc : 0 ≤ c+b)
    (hu : ∀ X, Legal H X → w ≤ f X + b * D H W t X)
    (hv : law W a (fun X => tilt H W t m X * f X) ≤
      c * law W a (fun X => tilt H W t m X * D H W t X)) :
    w ≤ (c+b) * D H W (m*a+t) ∅ := by
  let g := tilt H W t m
  let d := fun X => g X * D H W t X
  have hv' : law W a (fun X => w * g X) ≤ law W a (fun X => g X * f X + b * d X) := by
    apply law_mono ha
    intro X _
    by_cases hx : Legal H X
    · have hh := mul_le_mul_of_nonneg_right (hu X hx) (tilt_nn ht H W X m)
      exact hh.trans_eq (by unfold d g; ring)
    simp [d,g,tilt_zero hm hx]
  rw [law_scale,law_plus W a b (fun X => g X * f X) d] at hv'
  obtain ⟨hp,he⟩ := aggregate ha ht hm hb
  apply le_of_mul_le_mul_right _ hp
  calc
    _ ≤ c * law W a d + b * law W a d := hv'.trans (add_le_add hv le_rfl)
    _ = (c+b) * law W a d := (add_mul _ _ _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left he hc).trans_eq (by ring)

end Sprinkle

end
end Flagship.Containers.Routing
