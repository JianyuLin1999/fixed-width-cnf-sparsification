import PivotReach

/-!
# Growth of balls up to the boundary of a connected piece
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

theorem reach_in (hv : v ∈ vertices C) (i : ℕ) :
    reach C v i ⊆ vertices C := by
  induction i with
  | zero => simpa [reach]
  | succ i ih =>
    rw [reach]
    intro x hx
    obtain ⟨y,hy,h⟩ := mem_biUnion.mp hx
    rcases mem_step.mp h with rfl | ⟨E,he,_,hx⟩
    · exact ih hy
    exact supported he hx

theorem grow (hc : Whole C) (hv : v ∈ vertices C) (i : ℕ) :
    reach C v i = vertices C ∨ i+1 ≤ (reach C v i).card := by
  induction i with
  | zero => right; simp [reach]
  | succ i ih =>
    have ht := reach_in hv i
    have hu := step_up C v i
    have hn : (reach C v i).Nonempty := ⟨v,self_reach ..⟩
    rcases ih with he|hi
    · left
      exact Subset.antisymm (reach_in hv _) (he ▸ hu)
    by_cases he : reach C v i = vertices C
    · left
      exact Subset.antisymm (reach_in hv _) (he ▸ hu)
    obtain ⟨E,he',⟨x,hx,hv'⟩,y,hy,hy'⟩ := hc.2 _ ht hn he
    have hh : y ∈ reach C v (i+1) := by
      rw [reach]
      exact mem_biUnion.mpr ⟨x,hv',mem_step.mpr (.inr ⟨E,he',hx,hy⟩)⟩
    have ha := card_lt_card (show reach C v i ⊂ reach C v (i+1) from ⟨hu,fun h => hy' (h hh)⟩)
    right; omega

def separated (C : Host n) (P : Finset (Fin n)) (D : ℕ) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, y ∈ reach C x (D+D) → x = y

theorem apart_balls (hs : separated C P D) :
    Set.PairwiseDisjoint (↑P) (fun x => reach C x D) := by
  intro x hx y hy h
  refine disjoint_left.mpr fun z hx' hy' => ?_
  exact h (hs x hx y hy (reach_extend hx' (reach_rev hy')))

theorem whole_sep (hc : Whole C) (hs : separated C P D) (hp : P ⊆ vertices C) :
    D * P.card ≤ D + (vertices C).card := by
  by_cases h : P.card ≤ 1
  · nlinarith
  have hd : ∀ x ∈ P, D ≤ (reach C x D).card := by
    intro x hx
    rcases grow hc (hp hx) D with he|hi
    · have ht : P ⊆ {x} := by
        intro y hy
        have h₀ : y ∈ reach C x D := he ▸ hp hy
        exact mem_singleton.mpr (hs _ hx _ hy (reach_extend h₀ (self_reach C y D))).symm
      exact (h (by simpa using card_le_card ht)).elim
    omega
  have hu : P.biUnion (fun x => reach C x D) ⊆ vertices C :=
    biUnion_subset.mpr fun _ hx => reach_in (hp hx) _
  have hh := card_le_card hu
  rw [card_biUnion (apart_balls hs)] at hh
  have hl := (sum_le_sum hd).trans hh
  rw [sum_const,smul_eq_mul,Nat.mul_comm] at hl
  omega

end
end Flagship.Containers.Routing.Universality.Pivot
