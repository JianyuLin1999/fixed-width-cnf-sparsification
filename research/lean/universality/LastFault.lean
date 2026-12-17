import LastMap

/-!
# One conditional estimate for a fixed candidate set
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

namespace Hit.Last
open OrderLaw Twins
variable {R Q : Finset (Host n)} {σ : Fin m ↪ Fin n} {τ : Fin (m+1) ↪ Fin n}

theorem lift_cost (he : univ.map σ = univ \ S) (hs : S.Nonempty)
    (ha : almostEvery (inside σ G) (Δ+1) k)
    (hq : 0 ≤ q) (hu : q ≤ 1) (hb : Pin.Boost (m+1) m Δ k q) :
    (coin (pairs n) q fun A => mark (¬UniversalOn (G ∪ A) (m+1) Δ)) ≤ Pin.cost m (m+1) := by
  obtain ⟨τ,hτ⟩ := add_site he hs
  have hm : Antitone (fun A => mark (¬UniversalOn (G ∪ A) (m+1) Δ)) :=
    fun _ _ h => mark_order (mt (fun h' => on_more h' (union_subset_union Subset.rfl h)))
  refine (coin_more hq hu hm (Hit.respects τ)).trans ?_
  rw [coin_push (Finset.map_injective τ)]
  refine le_trans ?_ (hb Fin.castSuccEmb (Fin.last m) (last_set m) (inside σ G) ha)
  exact coin_mono hq hu fun A _ => mark_order (mt (transport_union hτ))

def shortage (Δ k : ℕ) (R : Finset (Host n)) :=
  ∃ G ∈ R, isolatedCount Δ G ≤ 0 ∧ ¬almostEvery G (Δ+1) k

def fee (Δ s n : ℕ) (_ : Finset (Fin n)) (R : Finset (Host (n-s))) :=
  min 1 (mark (shortage Δ (Pin.sizeAt (n-s) Δ) R) + Pin.cost (n-s) (n-s+1))

theorem fee_range (Δ s n : ℕ) (S : Finset (Fin n)) (R : Finset (Host (n-s))) :
    0 ≤ fee Δ s n S R ∧ fee Δ s n S R ≤ 1 := by
  have h₀ : 0 ≤ Pin.cost (n-s) (n-s+1) := by
    unfold Pin.cost Pin.loss
    have := slack_pos (n-s)
    have := slack_pos (n-s+1)
    positivity
  exact ⟨le_min zero_le_one (add_nonneg (mark_nonneg _) h₀),min_le_left ..⟩

def incident (Δ s : ℕ) (S : Finset (Fin n)) (R : Finset (Host n)) (A : Host n) :=
  ∃ G ∈ R, unhit Δ G = S ∧ ¬UniversalOn (G ∪ A) (n-s+1) Δ

theorem first_time (hr : Run (pairs n) R) (h : ∃ G ∈ R, unhit Δ G = S) (s : ℕ) :
    ∃ G ∈ R, unhit Δ G = S ∧
      ∀ A, incident Δ s S R A → ¬UniversalOn (G ∪ A) (n-s+1) Δ := by
  obtain ⟨G,hg,hm⟩ := exists_min_image (R.filter fun G => unhit Δ G = S) card
    (by obtain ⟨G,hg,h⟩ := h;exact ⟨G,mem_filter.mpr ⟨hg,h⟩⟩)
  obtain ⟨hg,he⟩ := mem_filter.mp hg
  refine ⟨G,hg,he,?_⟩
  rintro A ⟨H,hh,hx,hu⟩ ha
  have ht : G ⊆ H := by
    rcases hr.chain hg hh with h|h
    · exact h
    exact (eq_of_subset_of_card_le h (hm _ (mem_filter.mpr ⟨hh,hx⟩))).symm.subset
  exact hu (on_more ha (union_subset_union ht Subset.rfl))

end Hit.Last

end
end Flagship.Containers.Routing.Universality.Pivot
