import WindowEquivalent
import DecisionLength

/-!
# From the probability estimate to hereditary covers with one fingerprint
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section

namespace Window
universe u
variable {V : Type u} [DecidableEq V] {H : Graph V}
variable {W S I C T : Finset V} {v : V} {a b t β p q δ κ : ℝ} {r : ℕ}
variable {m : ℕ}


variable [Fintype V]

theorem hereditary (hk : 0 < κ) (h : Estimate.{u} r κ)
    (hq : 0 < q) (hd : δ < 4) (hr : ∀ E ∈ H, E.card ≤ r) (W : Finset V) :
    Decision.LocalMaps H W q δ (κ*q) 4 := by
  have hp := (equivalence hk).1.mp h V q hq
  exact Decision.from_intensity hk hq (by norm_num : (0:ℝ) < 4) hd hp hr W

/-- At fixed rank the same avoidance multiplier, times four, suffices.
There is no bound on q or on the number of vertices. -/
theorem containers (hk : 0 < κ) (h : Estimate.{u} r κ)
    (hq : 0 < q) (hd : 0 < δ) (hu : δ < 4)
    (hr : ∀ E ∈ H, E.card ≤ r) (W : Finset V) :
    Maps H W q δ (4*κ) :=
  (hereditary hk h hq hu hr W).maps hk hq hd hu

/-- A common constant for all ranks at least two. -/
theorem logarithmic {B : ℝ} (hb : 0 < B)
    (h : ∀ n : ℕ, 2 ≤ n → Estimate.{u} n (B * Real.log n))
    (hr : 2 ≤ r) (hq : 0 < q) (hd : 0 < δ) (hu : δ < 1/2)
    (hh : ∀ E ∈ H, E.card ≤ r) (W : Finset V) :
    Maps H W q δ ((4*B) * Real.log r) := by
  have hp : (1:ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  rw [mul_assoc]
  exact containers (mul_pos hb (Real.log_pos hp)) (h r hr) hq hd (by linarith) hh W

end Window
end
end Flagship.Containers.Routing
