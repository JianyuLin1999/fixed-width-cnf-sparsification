import SplitSpreadBound
import RepairPlan

/-!
# A residual price penalized by distance to the equality graphs
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}

open Dyad.Exact.Edit

/-- Residual price after deleting the vertices in every selected cover,
discounted by the edit cost of the remaining graph. -/
def editPrice (H : Graph V) (W : Finset V) (w : V → ℝ) (f : I → Finset V)
    (T : ℝ) (J : Finset I) :=
  left W w f T J - rho H w (W \ core W f J) / 72

theorem pool_sub : pool W f J P ⊆ W \ core W f J := by
  exact sdiff_subset_sdiff (filter_subset _ _) Subset.rfl

theorem pool_delete (hs : P ⊆ J) :
    (W \ core W f J) \ pool W f J P = W \ core W f P := by
  ext v
  simp only [pool,mem_sdiff]
  have ht : v ∈ core W f J → v ∈ core W f P := fun hv => core_anti hs hv
  tauto

theorem pools_apart (hu : J ⊆ P ∪ Q) :
    Disjoint (pool W f J P) (pool W f J Q) := by
  refine disjoint_left.mpr fun v hv hv' => ?_
  obtain ⟨hc,hn⟩ := mem_sdiff.mp hv
  refine hn (mem_core.mpr ⟨(mem_core.mp hc).1,fun i hi => ?_⟩)
  rcases mem_union.mp (hu hi) with h|h
  · exact (mem_core.mp hc).2 i h
  exact (mem_core.mp (mem_sdiff.mp hv').1).2 i h

theorem Family.edit_step (h : Family W w f T) (hw : ∀ v, 0 < w v)
    (H : Graph V) (hp : RowAt f J P) (hx : x ≤ extra W w f J P) :
    editPrice H W w f T P ≤ editPrice H W w f T J - (11/12)*x := by
  have he := rho_erase hw H (pool_sub (W:=W) (f:=f) (J:=J) (P:=P))
  rw [pool_delete hp.sub.1] at he
  change rho H w (W \ core W f J) - rho H w (W \ core W f P) ≤ extra W w f J P at he
  unfold editPrice
  linarith [h.gain hp,left_drop (T:=T) hp (le_refl (extra W w f J P))]

theorem Family.edit_trace (h : Family W w f T) (hw : ∀ v, 0 < w v) (hq : RowAt f J Q)
    (hx : x ≤ extra W w f J Q)
    (prior : ∀ R ⊂ J, (R.card:ℝ) ≤ (2:ℝ)^(editPrice H W w f T R))
    (hr : RowAt f Q P) :
    (P.card:ℝ) ≤ (2:ℝ)^(editPrice H W w f T J - (11/12)*(x+1)) := by
  refine (prior P (ssubset_trans hr.sub hq.sub)).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  linarith [h.edit_step hw H (T:=T) hq hx,h.edit_step hw H hr (h.gain hr)]

theorem Family.edit_count (h : Family W w f T) (hw : ∀ v, 0 < w v) (p : Match f J P Q)
    (prior : ∀ R ⊂ J, (R.card:ℝ) ≤ (2:ℝ)^(editPrice H W w f T R)) :
    (Q.card:ℝ) ≤ mass w (bloc W f J Q)*Q.card +
      (extra W w f J P - mass w (bloc W f J Q))*
      (2:ℝ)^(editPrice H W w f T J - (11/12)*2) := by
  refine h.recount p (by positivity) fun R hr => ?_
  simpa only [one_add_one_eq_two] using
    h.edit_trace hw p.second (h.gain p.second) prior hr

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
