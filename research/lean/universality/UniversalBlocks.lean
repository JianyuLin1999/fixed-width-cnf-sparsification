import UniversalPacking

/-!
# Clique copies forced by degree universality
-/
namespace Flagship.Containers.Routing.Universality
open Finset Function Fragments Sprinkle Filter
open scoped Classical Topology
noncomputable section
variable {n i j k l m Δ : ℕ} {p q x y z u a b d t δ ρ α ε ω : ℝ}

theorem packed_degree {P : Host n} (hr : Rows P (Δ+1)) : Deg (packed P) Δ := by
  intro v
  let U := (packed P).filter (fun E => v ∈ E)
  change U.card ≤ Δ
  rcases U.eq_empty_or_nonempty with h|⟨E,he⟩
  · rw [h,card_empty];omega
  obtain ⟨hm,hv⟩ := mem_filter.mp he
  obtain ⟨S,hs,h₁⟩ := mem_biUnion.mp hm
  have hv' := (mem_powersetCard.mp h₁).1 hv
  have hh : U ⊆ powersetCard 2 S := by
    intro T ht
    obtain ⟨hu,hv₁⟩ := mem_filter.mp ht
    obtain ⟨R,hR,ht'⟩ := mem_biUnion.mp hu
    rw [hr.2 S hs R hR v hv' ((mem_powersetCard.mp ht').1 hv₁)]
    exact ht'
  have hb : U.card ≤ (powersetCard 1 (S.erase v)).card := by
    refine card_le_card_of_injOn (fun T => T.erase v) ?_ ?_
    · intro T ht
      obtain ⟨ht₀,ht₁⟩ := mem_powersetCard.mp (hh ht)
      exact mem_powersetCard.mpr ⟨erase_subset_erase _ ht₀,
        by rw [card_erase_of_mem (mem_filter.mp ht).2,ht₁]⟩
    intro T ht R hr' heq
    calc
      T = insert v (T.erase v) := (insert_erase (mem_filter.mp ht).2).symm
      _ = insert v (R.erase v) := congrArg (insert v) heq
      _ = R := insert_erase (mem_filter.mp hr').2
  simpa [card_powersetCard,card_erase_of_mem hv',hr.1 S hs] using hb

def cliques (G : Host n) (k : ℕ) :=
  (powersetCard k (univ : Finset (Fin n))).filter fun S => powersetCard 2 S ⊆ G

def AllDegree (G : Host n) (Δ : ℕ) : Prop :=
  ∀ H : Host n, H ⊆ pairs n → Deg H Δ →
    ∃ σ : Equiv.Perm (Fin n), relabel H σ ⊆ G

theorem needed {G : Host n} (hu : AllDegree G Δ) :
    n < Δ+1 + (cliques G (Δ+1)).card * (Δ+1) := by
  obtain ⟨P,hp,hn⟩ := many_rows n (show 0 < Δ+1 by omega)
  obtain ⟨σ,hσ⟩ := hu _ (packed_edges P) (packed_degree hp)
  have h : P.image (Finset.map σ.toEmbedding) ⊆ cliques G (Δ+1) := by
    intro T ht
    obtain ⟨S,hs,rfl⟩ := mem_image.mp ht
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by rw [card_map,hp.1 _ hs]⟩,?_⟩
    intro E he
    obtain ⟨hm,hk⟩ := mem_powersetCard.mp he
    obtain ⟨F,hF,rfl⟩ := subset_map_iff.mp hm
    rw [card_map] at hk
    exact hσ (mem_image.mpr ⟨F,mem_biUnion.mpr
      ⟨S,hs,mem_powersetCard.mpr ⟨hF,hk⟩⟩,rfl⟩)
  have hc := card_le_card h
  rw [card_image_of_injective _ (Finset.map_injective _)] at hc
  exact hn.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _)

end
end Flagship.Containers.Routing.Universality
