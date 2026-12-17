import PolarChain
import GateConsequences

/-!
# Both logarithmic scales under legal deletion
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Shadow
variable {X Z : Finset V} {L : Finset V → Finset V → Prop}
variable {u z : Finset V × Finset V}

theorem exposed_maps (h : Exposed H) (hr : ∀ E ∈ H, E.card ≤ r) (hr' : 2 ≤ r)
    (hq : 0 < q) (hd : 0 < δ) (hd' : δ ≤ 4) :
    Maps H U q δ (393216 * Real.log r) := by
  have hl : 0 < Real.log r := Real.log_pos (by exact_mod_cast (show 1 < r by omega))
  rw [show 393216 * Real.log r = 4*(98304 * Real.log r) by ring]
  apply section_maps (by positivity) hd' hq hd
  intro _ S W _ _ hl
  have h' := h.branch S W
  exact exposed_comparison h' (residual_ok hl hr) hr' hq le_rfl

theorem exposed_tail (h : Exposed H) (hr : ranked H W r) (hr' : 2 ≤ r) (hq : 0 < q)
    (hp : 98304 * Real.log r * q ≤ p) (hp' : p ≤ 1)
    (ht : Heavy q (4*δ*q*W.card) H) :
    coin W p (okay H) ≤ Real.exp (-(δ*p*W.card)) := by
  have hl : 0 < Real.log r := Real.log_pos (by exact_mod_cast (show 1 < r by omega))
  have hp₀ : 0 ≤ p := le_trans (by positivity) hp
  obtain ⟨G,hg,hc⟩ := exposed_comparison h hr hr' hq hp
  have hb : Based H W := fun E he => ⟨(hr E he).1,(hr E he).2.1⟩
  apply (probability_bound hp₀ hp' hb).trans
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  apply le_of_mul_le_mul_left _ hq
  linarith [mul_le_mul_of_nonneg_left (ht G hg) hp₀]



end Shadow

end
end Flagship.Containers.Routing
