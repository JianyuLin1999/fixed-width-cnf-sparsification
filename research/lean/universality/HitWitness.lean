import HitOrdinary
import OrderTransport

/-!
# One fixed first clique controls all later coverage checks
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

namespace Hit

open OrderLaw
variable {R Q : Finset (Host n)}

theorem unhit_iff :
    v ∈ unhit Δ G ↔ ¬∃ T ∈ cliques G (Δ+1), v ∈ T := by
  simp [unhit,holes,vertices]

def Witness (Δ : ℕ) (R : Finset (Host n)) (v : Fin n) (T : Finset (Fin n)) :=
  v ∈ T ∧ T.card ≤ Δ+1 ∧ ∀ G ∈ R, v ∉ unhit Δ G → T ∈ cliques G (Δ+1)

theorem exists_witness (hr : Run (pairs n) R) (v : Fin n) (Δ : ℕ) :
    ∃ T, Witness Δ R v T := by
  by_cases h : (R.filter (fun G => v ∉ unhit Δ G)).Nonempty
  · obtain ⟨G,hg,hm⟩ := exists_min_image _ card h
    obtain ⟨hp,hv⟩ := mem_filter.mp hg
    rw [unhit_iff,not_not] at hv
    obtain ⟨T,ht,hv⟩ := hv
    obtain ⟨hs,hc⟩ := mem_filter.mp ht
    refine ⟨T,hv,(mem_powersetCard.mp hs).2.le,fun A ha hu => mem_filter.mpr ⟨hs,hc.trans ?_⟩⟩
    rcases hr.chain hp ha with h'|h'
    · exact h'
    exact (eq_of_subset_of_card_le h' (hm _ (mem_filter.mpr ⟨ha,hu⟩))).symm.subset
  exact ⟨{v},mem_singleton_self _,by simp, fun G hg hv => (h ⟨G,mem_filter.mpr ⟨hg,hv⟩⟩).elim⟩

def first (Δ : ℕ) (R : Finset (Host n)) (v : Fin n) :=
  if hr : Run (pairs n) R then (exists_witness hr v Δ).choose else {v}

theorem first_spec (hr : Run (pairs n) R) (v : Fin n) (Δ : ℕ) :
    Witness Δ R v (first Δ R v) := by
  rw [first,dif_pos hr]
  exact (exists_witness hr v Δ).choose_spec

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
