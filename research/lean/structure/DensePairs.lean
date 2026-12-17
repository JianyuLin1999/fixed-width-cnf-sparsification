import DenseBase

/-!
# Paired intersections imply degeneracy one and prevent ambiguous common points
-/
namespace Flagship.Containers.Routing.Cross.Dense
open Finset Function Fragments Shadow
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {H A C : Graph V} {S W E F U Z G D : Finset V} {u v : V}
variable {k m i l r t n d : ℕ} {q p a b : ℝ}


def Paired (H : Graph V) :=
  ∀ E ∈ H, ∀ v ∈ E, ∃ P : Finset V, v ∈ P ∧ P.card ≤ 2 ∧
    ∀ F ∈ H, E ≠ F → v ∈ F → E ∩ F ⊆ P

theorem Paired.sub (hh : Paired H) (hs : A ⊆ H) : Paired A := by
  intro E he v hv
  obtain ⟨P,hv,hc,h⟩ := hh E (hs he) v hv
  exact ⟨P,hv,hc,fun F hf => h F (hs hf)⟩

theorem Paired.two (hh : Paired H) (he : E ∈ H) (hf : F ∈ H)
    (hn : E ≠ F) : (E ∩ F).card ≤ 2 := by
  rcases (E ∩ F).eq_empty_or_nonempty with h|⟨v,hv⟩
  · simp [h]
  obtain ⟨P,_,hc,h⟩ := hh E he v (mem_inter.mp hv).1
  exact (card_le_card (h F hf hn (mem_inter.mp hv).2)).trans hc

theorem Paired.sparse (hh : Paired H) : Sparse H 1 := by
  apply Degenerate.sparse
  intro E he S hS hs
  obtain ⟨v,hv⟩ := hs
  obtain ⟨P,hp,hc,h⟩ := hh E he v (hS hv)
  refine ⟨v,hv,?_⟩
  have hu : S.filter (fun u => Clash H {v,u}) ⊆ P.erase v := by
    intro u hu
    obtain ⟨hu,hn,A,ha,B,hb,C,_,ht,_,hc'⟩ := mem_filter.mp hu
    have hj : A ≠ B := fun he =>
      hc' (Or.inr (by rw [←he,inter_self]; exact inter_subset_left))
    have hv' := mem_inter.mp (ht (mem_insert_self ..))
    have hu' := mem_inter.mp (ht (mem_insert_of_mem (mem_singleton_self _)))
    apply mem_erase.mpr
    refine ⟨fun h => by subst u; simp at hn,?_⟩
    by_cases he : E = A
    · exact h B hb (by rwa [he]) hv'.2 (mem_inter.mpr ⟨hS hu,hu'.2⟩)
    · exact h A ha he hv'.1 (mem_inter.mpr ⟨hS hu,hu'.1⟩)
  have hb := card_le_card hu
  rw [card_erase_of_mem hp] at hb
  omega

theorem impossible
    (h : ¬ (E ∩ F ⊆ E ∩ G ∨ E ∩ G ⊆ E ∩ F)) :
    E ≠ F ∧ E ≠ G ∧ F ≠ G := by
  exact ⟨fun e => h (Or.inr (by rw [←e,inter_self]; exact inter_subset_left)),
    fun e => h (Or.inl (by rw [←e,inter_self]; exact inter_subset_left)),
    fun e => h (Or.inl (by rw [e]))⟩

end
end Flagship.Containers.Routing.Cross.Dense
