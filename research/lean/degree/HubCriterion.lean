import HubEquivalent
import WindowFingerprint

/-!
# A restricted test for the full fixed-rank probability conjecture
-/
namespace Flagship.Containers.Routing.Hub
open Finset Function Fragments
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [DecidableEq V] {H A G : Graph V} {W U E S T B : Finset V}
variable {m r l : ℕ} {a q c x κ : ℝ}

/-- The near-minimal edge count can be prescribed separately at each price. -/
def Test (r : ℕ) (κ ε : ℝ) (L : ℝ → ℕ) : Prop :=
  ∀ q, 0 < q → q < ε → Sparse.{u} r (L q) q (κ*q) (κ/4)

theorem criterion {ε : ℝ} (hr : 2 ≤ r) (hk : 0 < κ) (he : 0 < ε) (L : ℝ → ℕ) :
    Window.Estimate.{u} r κ ↔ Test.{u} r κ ε L := by
  rw [(Window.equivalence hk).1]
  constructor
  · intro h q hq _ U _ A D ha y hh
    obtain ⟨G,hG,hl⟩ := h U q hq D A ha.rank
    change κ * bill q G ≤ 4 * loss (odds (κ*q)) A D at hl
    linarith only [hl,mul_le_mul_of_nonneg_left (hh G hG) hk.le]
  intro ht U _ q hq
  refine remove_cutoff he hq hk.le ?_
  intro m hm hb D A ha
  have hp : 0 < q/m := by positivity
  obtain ⟨G,hG,hh⟩ := optimum (ranked.base (r:=r) ha) (q/m)
  have h := general (ht _ hp hb) (mul_pos hk hp).le hp (by positivity) hr _ A D ha _ hh
  refine ⟨G,hG,?_⟩
  change κ * bill (q/m) G ≤ 4 * loss (odds (κ*(q/m))) A D
  linarith only [h]

theorem local_maps [Fintype V] {ε δ : ℝ} {L : ℝ → ℕ} (hr : 2 ≤ r)
    (hk : 0 < κ) (he : 0 < ε) (ht : Test.{u} r κ ε L)
    (hq : 0 < q) (hd : δ < 4) (h : ∀ E ∈ H, E.card ≤ r) (W : Finset V) :
    Decision.LocalMaps H W q δ (κ*q) 4 :=
  Window.hereditary hk ((criterion hr hk he L).mpr ht) hq hd h W

end
end Flagship.Containers.Routing.Hub
