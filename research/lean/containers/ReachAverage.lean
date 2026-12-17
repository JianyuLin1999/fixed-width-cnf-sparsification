import ReachEnds

/-!
# A rank-dependent bound for the expected remainder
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


namespace Reach


theorem report_bill (ht : 0 < t) (ht' : t ≤ 1) (hq : 0 ≤ q)
    (hu : 2*q ≤ t) (ha : 512*q ≤ a) (hk : 2 ≤ k)
    (hm : k-s = drops k j) (hn : Near H L)
    (hz : 1024 ≤ (2:ℝ)^j) (hv : 64*(L * chance t) ≤ 2^j) (hr : ranked H W k) (hy : Legal H Y) :
    ∑ _ ∈ reports H W Y (k-s), mass H W a t j Y * ((1/16:ℝ)^k * q^(k-s)) ≤
      mass H W a t j Y * ((1/2:ℝ)^k * (q/t) * D H W t Y) := by
  have hp := mass_nn (show 0 ≤ a by linarith) ht.le H W Y j
  have hd := D_nn ht.le hy W
  have hc : ((reports H W Y (k-s)).card:ℝ) ≤ (tightEnds H W Y (k-s)).card * (2:ℝ)^k :=
    by exact_mod_cast reports_size hr Y (k-s)
  have he : 0 < k-s := by unfold drops at hm;omega
  have hb := ending_total (W:=W) ht ht' hq hu hy he hm hn hz hv
  rw [sum_const,nsmul_eq_mul]
  calc
    _ ≤ ((tightEnds H W Y (k-s)).card * (2:ℝ)^k) *
        (mass H W a t j Y * ((1/16:ℝ)^k * q^(k-s))) := by gcongr
    _ = mass H W a t j Y * ((1/16:ℝ)^k * 2^k) * ((tightEnds H W Y (k-s)).card * q^(k-s)) := by ring
    _ ≤ mass H W a t j Y * ((1/16:ℝ)^k * 2^k) *
        ((2:ℝ)^k * (2 * (q/t) * D H W t Y)) := by gcongr
    _ = mass H W a t j Y * (((1/16:ℝ)^k * 2^k * (2^k*2)) * (q/t) * D H W t Y) := by ring
    _ ≤ _ := by have hh := absorb hk; gcongr

theorem average (ht : 0 < t) (ht' : t ≤ 1) (hj : 4 ≤ j) (hq : 0 ≤ q)
    (hu : 2*q ≤ t) (ha : 512*q ≤ a) (hk : 2 ≤ k)
    (hm : k-s = drops k j) (hn : Near H L)
    (hz : 1024 ≤ (2:ℝ)^j) (hv : 64*(L * chance t) ≤ 2^j) (hr : ranked H W k) :
    law W a (fun X => tilt H W t (4*j) X *
        bill q (remain H (rare H W X t (cutoff j) s) X)) ≤
      ((1/2:ℝ)^k * (q/t)) * law W a (fun Y => tilt H W t (4*j) Y * D H W t Y) := by
  let b := (1/2:ℝ)^k * (q/t)
  have he : (fun Y => b * (tilt H W t (4*j) Y * D H W t Y)) =
      (fun Y => tilt H W t (4*j) Y * (b * D H W t Y)) := by funext;ring
  have hj' : 0 < j := by omega
  rw [←law_scale W a b,he,restrict_law hj',restrict_law hj']
  exact div_le_div_of_nonneg_right ((send_all ht.le hj hq ha hk hm hr).trans
    (sum_le_sum fun Y hy => report_bill ht ht' hq hu ha hk hm hn hz hv hr (mem_filter.mp hy).2))
      (by positivity)

end Reach
end Sprinkle

end
end Flagship.Containers.Routing
