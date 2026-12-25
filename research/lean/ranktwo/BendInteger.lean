import BendCount
import BendPacking
import BendDefect
import BendRound

/-!
# Distance of the optimum price from the integers
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T K ε η μ τ : ℝ}

def defects (H : Graph V) (W : Finset V) (w : V → ℝ) :=
  dev H W w + edgeSum H W w (common H W w) + edgeSum H W w (openPaths H W w)

theorem defects_nn (hw : ∀ i, 0 < w i) (H : Graph V) (W : Finset V) :
    0 ≤ defects H W w :=
  add_nonneg (add_nonneg (dev_nn hw H W) (edges_nn hw (common_nn hw H W) H W))
    (edges_nn hw (paths_nn hw H W) H W)

theorem clipped_gap (hr : ranked H W 2) (ho : Loopless H) (hw : ∀ i, 0 < w i)
    (hK : 0 ≤ K) (hd : ∀ i ∈ W, deg H W w i ≤ K) :
    gap (Fragments.price (clip H W w) H) ≤
    16*(1+K)*dev H W w + edgeSum H W w (common H W w) + 8*edgeSum H W w (openPaths H W w) := by
  obtain ⟨n,h⟩ := count hr ho hw
  dsimp only at h
  have hl := fourth_loss hr ho hw hK hd
  have ha := clip_pos hw H W
  have hb := clip_le hw H W
  have hh := edges_mono (H:=H) (W:=W) ha hb (common_nn ha H W) (common_mono hb H W)
  have hn := edges_nn ha (common_nn ha H W) H W
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  refine (gap_le _ n).trans (abs_le.mpr ⟨?_,?_⟩) <;> linarith only [h₁,h₂,hl,hh,hn]

/-- The distance to an integer is controlled by the total weighted deviation
from degree one, ordered triangles, and walks of length three that fail to close. -/
theorem price_gap (hr : ranked H W 2) (ho : Loopless H) (hw : ∀ i, 0 < w i)
    (hg : Covers G H) (hc : Costly H w (Fragments.price w G))
    (hK : 0 ≤ K) (hd : ∀ i ∈ W, deg H W w i ≤ K) :
    gap (Fragments.price w G) ≤ 20*(1+K)*defects H W w := by
  have hh : Hits H H :=
    ⟨fun E he => ⟨E,he,Subset.rfl⟩,fun E he => (hr E he).1⟩
  have hv := clip_cost hr ho hw G (to_hits hg)
  have he := gap_lip (Fragments.price w G) (Fragments.price (clip H W w) H)
  rw [abs_of_nonneg (sub_nonneg.mpr hv)] at he
  have h₁ := dev_nn hw H W
  have h₂ := edges_nn hw (common_nn hw H W) H W
  have h₃ := edges_nn hw (paths_nn hw H W) H W
  unfold defects
  linarith only [hc H hh,he,cost_loss hr ho hw,clipped_gap hr ho hw hK hd,
    h₁,h₂,h₃,mul_nonneg hK h₁,mul_nonneg hK h₂,mul_nonneg hK h₃]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
