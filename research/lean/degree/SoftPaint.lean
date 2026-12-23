import SoftCount

/-!
# Reusing the earlier colors for short edges
-/
namespace Flagship.Containers.Routing.Soft.Families
open Finset Function Fragments Shadow Pivotal Traces
open scoped Classical
noncomputable section
variable {V U : Type} [DecidableEq V] [DecidableEq U] {H A C G : Graph V}
variable {W X Y Z E F S T P R D : Finset V} {v : V}
variable {a b t x q u c y w δ : ℝ} {k n m d r l h i j s z : ℕ}

/-- Each edge gets a small enough index and a length bound relative to neighbors. -/
def Colored (H : Graph V) (f : Finset V → ℕ) (r : ℕ) :=
  ∀ E ∈ H, f E < colors r ∧ f E ≤ 2*E.card^2 ∧
    ∀ F ∈ H, f E = f F → 2 ≤ (E ∩ F).card → E.card ≤ 2^(F.card-1)

variable {f : Finset V → ℕ}

theorem free_color (hp : PairCap H) (f : Finset V → ℕ) (E : Finset V) :
    ∃ j, j ≤ 2*E.card^2 ∧ ∀ F ∈ H, 2 ≤ (E ∩ F).card → j ≠ f F := by
  have hn : ¬ range (2*E.card^2+1) ⊆ (neighborsOf H E).image f := by
    intro h
    have hh := (card_le_card h).trans (card_image_le.trans (hp.count E))
    rw [card_range] at hh
    omega
  obtain ⟨j,hj,hh⟩ := not_subset.mp hn
  exact ⟨j,Nat.le_of_lt_succ (mem_range.mp hj),
    fun F hf he h => hh (mem_image.mpr ⟨F,mem_filter.mpr ⟨hf,he⟩,h.symm⟩)⟩

theorem extend_color (hf : Colored H f r) (hp : PairCap H)
    (he : E ∉ H) (hs : E.card ≤ tower (startAt r)) :
    ∃ g, Colored (insert E H) g r := by
  obtain ⟨j,hj,h⟩ := free_color hp f E
  let g := fun F => if F = E then j else f F
  have hg : g E = j := if_pos rfl
  have hm (F) (hF : F ∈ H) : g F = f F := if_neg (fun heq : F = E => he (heq ▸ hF))
  refine ⟨g,?_⟩
  intro A ha
  rcases mem_insert.mp ha with hA|hA
  · subst A
    rw [hg]
    refine ⟨lt_of_le_of_lt (hj.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hs 2)))
      (enough_colors _),hj,?_⟩
    intro F hF hh hi
    rcases mem_insert.mp hF with rfl|hF'
    · exact root_cap _
    exact (h F hF' hi (hh.trans (hm F hF'))).elim
  rw [hm _ hA]
  obtain ⟨h₁,h₂,h₃⟩ := hf A hA
  refine ⟨h₁,h₂,?_⟩
  intro F hF hh hi
  rcases mem_insert.mp hF with hF'|hF'
  · subst F
    rw [inter_comm] at hi
    exact (h _ hA hi (hg.symm.trans hh.symm)).elim
  exact h₃ _ hF' (hh.trans (hm F hF')) hi

end
end Flagship.Containers.Routing.Soft.Families
