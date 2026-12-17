import FutureSwitch

/-!
# Charging the entire residual family to the future loss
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

theorem report_bill (ht : 0 < t) (ht' : t ≤ 1) (hq : 0 ≤ q)
    (hu : 2*q ≤ t) (ha : 512*q ≤ a) (hk : 2 ≤ k)
    (hm : k-s = drops k j) (hn : W.card ≤ 2^j) (hr : ranked H W k) (hy : Legal H Y) :
    ∑ _ ∈ reports H W Y (k-s), mass H W a t j Y * ((1/16:ℝ)^k * q^(k-s)) ≤
      mass H W a t j Y * ((1/2:ℝ)^k * (q/t) * D H W t Y) := by
  have hp := mass_nn (show 0 ≤ a by linarith) ht.le H W Y j
  have hd := D_nn ht.le hy W
  have hc : ((reports H W Y (k-s)).card:ℝ) ≤ (endings H W Y (k-s)).card * (2:ℝ)^k :=
    by exact_mod_cast reports_size hr Y (k-s)
  have he : 0 < k-s := by unfold drops at hm;omega
  have hb := ending_total ht ht' hq hu hy he hm hn
  rw [sum_const,nsmul_eq_mul]
  calc
    _ ≤ ((endings H W Y (k-s)).card * (2:ℝ)^k) *
        (mass H W a t j Y * ((1/16:ℝ)^k * q^(k-s))) := by gcongr
    _ = mass H W a t j Y * ((1/16:ℝ)^k * 2^k) * ((endings H W Y (k-s)).card * q^(k-s)) := by ring
    _ ≤ mass H W a t j Y * ((1/16:ℝ)^k * 2^k) *
        ((2:ℝ)^k * (2 * (q/t) * D H W t Y)) := by gcongr
    _ = mass H W a t j Y * (((1/16:ℝ)^k * 2^k * (2^k*2)) * (q/t) * D H W t Y) := by ring
    _ ≤ _ := by have hh := absorb hk; gcongr

theorem restrict_law (hm : 0 < j) (H : Graph V) (W : Finset V) (t a : ℝ)
    (f : Finset V → ℝ) :
    law W a (fun X => tilt H W t (4*j) X * f X) =
      (∑ X ∈ inputs H W, mass H W a t j X * f X) / (Real.exp a)^W.card := by
  rw [law,op,inputs,sum_filter]
  congr 1
  apply sum_congr rfl
  intro X _
  by_cases hx : Legal H X
  · rw [if_pos hx,mass,mul_assoc]
  rw [if_neg hx,tilt_zero (by omega) hx,zero_mul,mul_zero]

end Sprinkle

end
end Flagship.Containers.Routing
