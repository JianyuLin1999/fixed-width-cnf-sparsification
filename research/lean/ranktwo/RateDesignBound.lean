import RateDesignPenalty

/-!
# Lower bounds on both prices for graphs with small rectangle discrepancies
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
namespace Design

variable {n m : ℕ} {W : ℝ}

variable {V : Type*} [DecidableEq V] {H : Graph V} {U : Finset V} {w : V → ℝ}
variable {d δ : ℝ}

theorem Flat.costly (h : Flat H w d δ) (hw : ∀ v, 0 < w v)
    (hr : ranked H U 2) (ho : Loopless H) (hd : 0 < d) :
    Costly H w (vol w U - d/2 - δ/2) := by
  intro G hg
  let S := sites G U
  let B := U \ S
  have hs : vol w B + vol w S = vol w U := vol_sub (sites_in _ _) w
  have hl : vol w S + links H w B B/2 ≤ Fragments.price w G := lower_by_links hr ho hw hg
  have hq : 2*vol w B - d ≤ vol w B * vol w B / d := by
    rw [le_div_iff₀ hd]
    nlinarith only [sq_nonneg (vol w B - d)]
  linarith only [hs,hl,hq,(abs_le.mp (h B B)).1]

theorem Flat.rho_lower (h : Flat H w d δ) (hw : ∀ v, 0 < w v)
    (hd : 4 ≤ d) (he : δ ≤ 1/16) (U : Finset V) :
    vol w U - d/4 - δ ≤ rho H w U := by
  obtain ⟨B,hb,c,p,hc⟩ := minimum hw H U
  have hq : vol w B - d/4 ≤ vol w B * vol w B / d := by
    rw [le_div_iff₀ (by linarith : 0 < d)]
    nlinarith only [sq_nonneg (vol w B - d/2)]
  linarith only [hc,hq,h.clear_bound hw hd he p,vol_sub hb w,(abs_le.mp (h B B)).1]

end Design
end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
