import GatePrice

/-!
# The two conjectured bounds for matroid gates on disjoint subtrees
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {L : ℕ → Finset V} {D : Finset ℕ} {σ : Finset ℕ → Prop} {o : ℕ → ℕ}
  {Q : ℕ → Finset V → Prop} {P : Finset V → Prop} {T : Finset V}
  {w : ℕ → ℝ} {J : ℕ → Finset V → Finset V} {F : Finset V → Finset V}

theorem gate_maps (h : MatModel H U) (hr : ∀ E ∈ H, E.card ≤ r) (hr' : 2 ≤ r)
    (hq : 0 < q) (hd : 0 < δ) (hd' : δ ≤ 4) :
    Maps H U q δ (196608 * Real.log r) := by
  have hl : 0 < Real.log r := Real.log_pos (by exact_mod_cast (show 1 < r by omega))
  rw [show 196608 * Real.log r = 4*(49152 * Real.log r) by ring]
  apply section_maps (by positivity) hd' hq hd
  intro _ S W hs _ hl
  have h' := h.branch (subset_union_left.trans hs) (subset_union_right.trans hs) hl
  exact gate_comparison h' (residual_ok hl hr) hr' hq le_rfl

theorem gate_tail (h : MatModel H W) (hr : ranked H W r) (hr' : 2 ≤ r) (hq : 0 < q)
    (hp : 49152 * Real.log r * q ≤ p) (hp' : p ≤ 1)
    (ht : Heavy q (4*δ*q*W.card) H) :
    coin W p (okay H) ≤ Real.exp (-(δ*p*W.card)) := by
  have hl : 0 < Real.log r := Real.log_pos (by exact_mod_cast (show 1 < r by omega))
  have hp₀ : 0 ≤ p := le_trans (by positivity) hp
  obtain ⟨G,hg,hc⟩ := gate_comparison h hr hr' hq hp
  have hb : Based H W := fun E he => ⟨(hr E he).1,(hr E he).2.1⟩
  apply (probability_bound hp₀ hp' hb).trans
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  apply le_of_mul_le_mul_left _ hq
  linarith [mul_le_mul_of_nonneg_left (ht G hg) hp₀]


end
end Flagship.Containers.Routing
