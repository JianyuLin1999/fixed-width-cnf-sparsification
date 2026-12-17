import ReverseDistance

/-!
# A comparison between preassigned and adaptive deletions suffices
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}


/-- This is a hypothesis, not a guarantee of the existence of such assignments.
Both expectations are unconditional under product measures. -/
def Advance (V : Type*) [DecidableEq V] (r : ℕ) (a d b : ℝ) : Prop :=
  ∀ W : Finset V, ∀ H : Graph V, ranked H W r →
    ∃ J, Points W H J ∧ charge W a J ≤ b * law W (d*a) (edits H)

theorem advance_bound (ha : 0 ≤ a) (hd : 0 ≤ d) (hb : 0 ≤ b) (h : Advance V r a d b) :
    HeadBound V r a (2*d) b := by
  intro W H hr
  obtain ⟨J,hj,hu⟩ := h W H hr
  rw [mul_assoc]
  exact ⟨J,hj,hu.trans (mul_le_mul_of_nonneg_left
    (clean_loss (mul_nonneg hd ha) hr.base) hb)⟩

theorem bound_advance (ha : 0 ≤ a) (hd : 0 ≤ d) (hb : 0 ≤ b) (h : HeadBound V r a d b) :
    Advance V r a (2*d) (b * Real.log (1+Real.exp (d*a))) := by
  intro W H hr
  obtain ⟨J,hj,hu⟩ := h W H hr
  refine ⟨J,hj,hu.trans ?_⟩
  rw [mul_assoc,mul_assoc 2 d a]
  exact mul_le_mul_of_nonneg_left (reverse_clean (mul_nonneg hd ha) hr.base) hb

/-- Only needs the comparison at a single intensity. -/
theorem advance_maps (hk : 0 < k) (hR : r ≤ 2^k)
    (hq : 0 < q) (hδ : 0 < δ) (hd : 1/2 ≤ d) (hb : δ ≤ 4*(2*d)*b)
    (h : 4096*k*q ≤ 1 → Advance V r (4096*k*q) d b)
    (hr : ∀ E ∈ H, E.card ≤ r) (W : Finset V) :
    Maps H W q δ (2*(4*(2*d)*b)*((2*d)*(4096*k))) := by
  have hd' : 0 < d := by linarith
  have hb' : 0 < b := pos_of_mul_pos_right (hδ.trans_le hb) (by positivity)
  exact head_maps hk hR hq hδ (by linarith) hb
    (fun hx => advance_bound (by positivity) hd'.le hb'.le (h hx)) hr W



end
end Flagship.Containers.Routing
