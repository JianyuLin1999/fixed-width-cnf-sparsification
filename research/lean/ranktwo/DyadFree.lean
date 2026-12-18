import DyadSecant
import DyadExpect

/-!
# Bounding the charge from available endpoints
-/
namespace Flagship.Containers.Routing.Precision.Dyad
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}
variable {σ θ η ρ θ₀ B₁ U₀ α₀ b₀ x₀ : ℝ} {y₀ : V}
open Real

theorem free_ub (hw : ∀ v, 0 < w v) (ht : 0 ≤ t) (hz : 0 < z) (hz' : z ≤ 1/16)
    (hb : log 2 + 4*z ≤ b) (h : Exposed H W w t b) :
    freeSum H W w t ≤ (1-z/2)*paid H W w t w +
      2*paid H W w t (fun v => w v * low H W w z v) := by
  unfold freeSum paid
  rw [Finset.mul_sum,Finset.mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro v _
  obtain ⟨ha,ha'⟩ := allow_bounds (H:=H) (W:=W) hw ht v
  have hx := site_slope hz hz' hb (degree_nn hw H W v) ha ha' (pin_ceil hw ht h v)
  unfold low
  linarith only [mul_le_mul_of_nonneg_left hx (hw v).le]

theorem degree_ub (hr : ranked H W 2) (hw : ∀ v, 0 < w v) (hm : 1 ≤ M)
    (ht : 0 < t) (ht' : t ≤ M^4) (hb : 1/2 ≤ b) (hu : b ≤ t)
    (h : Exposed H W w t b) (hv : v ∈ W) : deg H W w v ≤ 10*M := by
  have hp := pin_floor hr.base hw ht (by linarith) hu h hv
  exact cap_degree hm ht ht' hb (degree_nn hw H W v)
    (le_of_mul_le_mul_right (hp.trans (pin_ceil hw ht.le h v))
      (Profile.safe hr.base ht.le (fun v _ => hw v)).1)

end
end Flagship.Containers.Routing.Precision.Dyad
