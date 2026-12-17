import PivotSplit

/-!
# Component count and the one-density inequality
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

def parts (C : Host n) : ℕ :=
  if h : ∃ k, Parts C k then h.choose else 0

theorem has_parts (hn : C.Nonempty) : Parts C (parts C) := by
  unfold parts
  rw [dif_pos (decompose hn)]
  exact (decompose hn).choose_spec

theorem vertex_bound (hc : C ⊆ pairs n) : (vertices C).card ≤ 2 * C.card := by
  refine card_biUnion_le.trans ?_
  simp only [id_eq]
  rw [sum_congr rfl (g:=fun _ => 2) (fun _ he => (mem_powersetCard.mp (hc he)).2),
    sum_const,smul_eq_mul,Nat.mul_comm]

theorem vertex_two (hn : C.Nonempty) (hc : C ⊆ pairs n) : 2 ≤ (vertices C).card := by
  obtain ⟨E,he⟩ := hn
  exact (mem_powersetCard.mp (hc he)).2.ge.trans (card_le_card (supported he))

theorem Parts.size (hp : Parts C k) (hc : C ⊆ pairs n) :
    1 ≤ k ∧ k ≤ (vertices C).card := by
  induction hp with
  | one h => exact ⟨le_rfl,le_trans (by decide) (vertex_two h.1 hc)⟩
  | join _ _ hd ih ij =>
    obtain ⟨ha,hb⟩ := union_subset_iff.mp hc
    obtain ⟨h₁,h₂⟩ := ih ha
    obtain ⟨h₃,h₄⟩ := ij hb
    rw [union_vertices,card_union_of_disjoint hd]
    omega

theorem Parts.density (hp : Parts C k) (hc : C ⊆ pairs n) (ho : One C ρ) :
    (C.card:ℝ) ≤ ρ * ((vertices C).card - (k:ℝ)) := by
  induction hp with
  | one h => simpa using ho _ Subset.rfl h.1
  | join _ _ hd ih ij =>
    obtain ⟨ha,hb⟩ := union_subset_iff.mp hc
    have h₁ := ih ha (fun _ hf => ho _ (hf.trans subset_union_left))
    have h₂ := ij hb (fun _ hf => ho _ (hf.trans subset_union_right))
    rw [union_vertices,card_union_of_disjoint hd,card_union_of_disjoint (no_common hd ha)]
    push_cast
    linarith

end
end Flagship.Containers.Routing.Universality.Pivot
