import PivotMeanAfter

/-!
# The two matching-side inputs as explicit propositions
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


def Full (d : ℕ) (V : Finset (Fin n)) (R : Host n) : Prop :=
  ∃ M ⊆ R, Rows M d ∧ vertices M = V

/-- The polynomial version of the perfect matching estimate needed below.
The vertex set can be any finite subset of an initial segment. -/
def MatchingInput (d : ℕ) : Prop :=
  ∀ x : ℝ, 0 < x → ∃ z : ℝ, 0 < z ∧ ∃ N : ℕ, ∀ n : ℕ,
    ∀ V : Finset (Fin n), N ≤ V.card → d ∣ V.card →
    ∀ π : ℝ, 0 ≤ π → π ≤ 1 → (1+x)*meanUnit V.card (d-1) ≤ π →
      coin (powersetCard d V) π (fun R => mark (¬Full d V R)) ≤ rate V.card z

/-- The domination inequality given by the clique coupling, applied once
to the full vertex set. Both probability sequences are asymptotic. -/
def CouplingInput (d : ℕ) : Prop :=
  ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧
    ∀ p π : ℕ → ℝ, (∀ᶠ n in atTop,
      0 ≤ p n ∧ p n ≤ 1 ∧ p n ≤ (n:ℝ)^(-exponent d+ε) ∧
      0 ≤ π n ∧ π n ≤ 1 ∧ π n ≤ (1-rate n δ)*(p n)^(d.choose 2)) →
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∀ P : Host n → Prop, (∀ G H, G ⊆ H → P G → P H) →
        coin (pairs n) (p n) (fun G => mark (¬P G)) ≤
          coin (layer n d) (π n) (fun R => mark (¬P (packed R))) + e n

theorem full_available {R : Host n} (h : Full d (univ \ U) R) :
    available (packed R) d U := by
  obtain ⟨M,hm,hr,he⟩ := h
  refine ⟨M,⟨hr,biUnion_subset_biUnion_of_subset_left _ hm⟩,?_⟩
  rw [holes,he]
  ext x
  simp

theorem stocked_mono (hs : G ⊆ H) (hg : stocked G d b a) : stocked H d b a := by
  intro s h
  refine (hg s h).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro U hu
  obtain ⟨hu,M,⟨hr,hp⟩,he⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨hu,M,⟨hr,hp.trans hs⟩,he⟩

end
end Flagship.Containers.Routing.Universality.Pivot
