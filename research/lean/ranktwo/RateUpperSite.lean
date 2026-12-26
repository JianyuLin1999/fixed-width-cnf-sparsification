import RepairStability

/-!
# The upper stability coefficient and a compulsory site
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {t C : ℝ}

/-- Coefficient in the upper estimate at the minimum integral cover price. -/
def ValidUpper (t C : ℝ) : Prop :=
  ∀ {V : Type} [DecidableEq V] {H G : Graph V} {W : Finset V} {w : V → ℝ},
    ranked H W 2 → (∀ i, 0 < w i) → Hits G H → Costly H w (Fragments.price w G) →
      slack H W w t (Fragments.price w G) ≤ C * rho H w W

theorem upperRate_valid (ht : 0 < t) : ValidUpper t (upperRate t) := by
  intro V inst H G W w hr hw hh _
  exact sub_le_iff_le_add'.mpr (upper hr hw ht hh)

/-- Bounding the optimum by the cost of buying every edge. -/
theorem ValidUpper.all_edges (h : ValidUpper t C) (ht : 0 < t)
    {V : Type} [DecidableEq V] {H : Graph V} {W : Finset V} {w : V → ℝ}
    (hr : ranked H W 2) (hw : ∀ i, 0 < w i) :
    Dloss H W w t - (t-rebate t)*Fragments.price w H ≤ C * rho H w W := by
  obtain ⟨G,hg,hc⟩ := Precision.optimum hr.base hw
  have he : Hits H H := ⟨fun E hE => ⟨E,hE,Subset.rfl⟩,fun E hE => (hr E hE).1⟩
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left (hc H he) (curve_pos ht).le) _).trans
    (h hr hw (to_hits hg) hc)

theorem ValidUpper.singleton (h : ValidUpper t C) (ht : 0 < t) : rebate t ≤ C := by
  let W : Finset Bool := {false}
  let w : Bool → ℝ := fun _ => 1
  have hw : ∀ i, 0 < w i := fun _ => one_pos
  have hr : ranked (singles W) W 2 := by
    intro E hE
    obtain ⟨hn,hs,hk⟩ := sites_rank W E hE
    exact ⟨hn,hs,hk.trans (by decide)⟩
  have hp : Fragments.price w (singles W) = 1 := by simp [w,W,singles,Fragments.price]
  have hl := h.all_edges ht hr hw
  rw [Dloss,all_single,log_exp,neg_neg,hp,show ∑ i ∈ W, w i = 1 by simp [W,w]] at hl
  have hv : rebate t ≤ C * rho (singles W) w W := by linarith only [hl]
  have hc := pos_of_mul_pos_left ((rebate_pos ht).trans_le hv) (rho_nn hw _ _)
  have hd : rho (singles W) w W ≤ 1 := by
    simpa [vol,W,w] using (Layout.all (singles W) w W).bound hw
  exact hv.trans (mul_le_of_le_one_right hc.le hd)

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
