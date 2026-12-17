import PivotAvoid

/-!
# Eligibility survives the repair of the available vertex set
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

variable {z₀ t₀ : Fin m} {I I' : Finset (Ticket n m)} {L : Finset (Host n)}


def eligible (D : ℕ) (U : Finset (Fin n)) (C : Host n) : Prop :=
  D * (vertices C \ U).card ≤ D * parts C + 2 * C.card

def trial (D : ℕ) (U : Finset (Fin n)) (L : Finset (Host n)) : Finset (Host n) :=
  L.filter (eligible D U)

theorem Valid.sub (hl : Valid L) {A : Finset (Host n)} (ha : A ⊆ L) : Valid A :=
  fun C hc => hl C (ha hc)

theorem post_test (hn : C.Nonempty) (hc : C ⊆ pairs n) (hv : vertices C ⊆ W)
    (hf : Set.InjOn f W) (hs : separated J ((W \ U).image f) D)
    (hr : respects C J f) : eligible D U C := by
  have ht : vertices C \ U ⊆ W \ U := sdiff_subset_sdiff hv Subset.rfl
  have hx : separated C (vertices C \ U) D := by
    intro x h y h' hy
    have ha := (mem_sdiff.mp (ht h)).1
    have hb := (mem_sdiff.mp (ht h')).1
    exact hf ha hb (hs (f x) (mem_image_of_mem _ (ht h)) (f y)
      (mem_image_of_mem _ (ht h')) (hr.ball hy))
  exact ((has_parts hn).anchors hx sdiff_subset).trans
    (Nat.add_le_add_left (vertex_bound hc) _)

theorem avoid_after_repair (hm : 0 < m) (hw : W.card = m) (hj : J ⊆ pairs m)
    (hd : Deg J Δ) (hl : Valid L) (hb : Disjoint W (heavy m Δ (trial D U L)))
    (ht : total m Δ (trial D U L) ≤ m / 32)
    (hy : ((W \ U).card:ℝ) * breadth Δ D ≤ m / 32) :
    ∃ f : Fin n → Fin m, Set.InjOn f W ∧ ∀ C ∈ L, vertices C ⊆ W → ¬respects C J f := by
  obtain ⟨f,hf,hs,ha⟩ := restricted_injection hm hw hj hd
    (hl.sub (filter_subset ..)) hb ht sdiff_subset hy
  refine ⟨f,hf,?_⟩
  intro C hc hv hr
  exact ha C (mem_filter.mpr ⟨hc,post_test (hl C hc).1 (hl C hc).2 hv hf hs hr⟩)
    hv hr

end
end Flagship.Containers.Routing.Universality.Pivot
