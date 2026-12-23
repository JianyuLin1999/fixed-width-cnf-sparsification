import KeepLayer
import KeepLimit

/-!
# The cubic coefficient counts one-for-two exchanges
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

open Filter Topology

theorem leading (H : Graph V) (W : Finset V) (z h w : V → ℝ) :
    cubic H W z h w = layer H W z (fun v => z v * h v) (fun v => w v * h v) 2 :=
  (layer_eq H W z h (fun v => w v * h v) 2).symm

theorem limit (hb : Based H W) (z h w : V → ℝ) :
    Tendsto (fun t : ℝ => gap H W z (fun v => t * h v) w / t^3)
      (𝓝[≠] 0) (𝓝 (layer H W z (fun v => z v * h v) (fun v => w v * h v) 2)) := by
  rw [←leading]
  exact asymptotic hb z h w

theorem layer_bound (hb : Based H W) (hr : ∀ E ∈ H, E.card ≤ k + 1)
    (hz : ∀ v, 0 ≤ z v) (hd : 0 ≤ d) (hd' : d ≤ 1) (hw : ∀ v, 0 ≤ w v) (m : ℕ) :
    Transversal.activity d k ^ m * d * layer H W z z w m ≤ gap H W z (fun _ => d) w := by
  rw [←layer_scale]
  exact (layer_le H W hz (fun v => mul_nonneg (hz v) (Transversal.activity_nn hd hd' k))
    (fun v => mul_nonneg (hw v) hd) m).trans (rank hb hr hz hd hd' hw).1

theorem uniform_cubic (hb : Based H W) (z w : V → ℝ) :
    Tendsto (fun t : ℝ => gap H W z (fun _ => t) w / t^3)
      (𝓝[≠] 0) (𝓝 (layer H W z z w 2)) := by
  simpa only [mul_one] using limit hb z (fun _ => 1) w

end
end Flagship.Containers.Routing.Persistence
