import WindowLimit

/-!
# The test graph with one complete remaining block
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


def UniversalOn (G : Host n) (m Δ : ℕ) : Prop :=
  ∀ H : Host m, H ⊆ pairs m → Deg H Δ →
    ∃ σ : Fin m ↪ Fin n, H.image (Finset.map σ) ⊆ G

theorem on_self (ha : AllDegree G Δ) : UniversalOn G n Δ := by
  intro H he hd
  obtain ⟨σ,hσ⟩ := ha H he hd
  exact ⟨σ.toEmbedding,hσ⟩

def fillTest (M : Host n) := packed M ∪ complete (holes M)

theorem fillTest_simple (M : Host n) : fillTest M ⊆ pairs n :=
  union_subset (packed_edges M) (complete_pairs _)

theorem filled_degree {M : Host n} (hr : Rows M (Δ+1)) (hs : (holes M).card ≤ Δ) :
    Deg (fillTest M) Δ := by
  intro v
  by_cases hv : v ∈ holes M
  · let L := (fillTest M).filter (fun E => v ∈ E)
    have h (E) (he : E ∈ L) : E ∈ complete (holes M) := by
      obtain ⟨hu,hv'⟩ := mem_filter.mp he
      rcases mem_union.mp hu with h|h
      · exact ((mem_sdiff.mp hv).2 (packed_on M (supported h hv'))).elim
      exact h
    have hc : L.card ≤ (powersetCard 1 (holes M)).card := by
      refine card_le_card_of_injOn (fun T => T.erase v) ?_ ?_
      · intro T ht
        obtain ⟨ht₀,ht₁⟩ := mem_powersetCard.mp (h T ht)
        exact mem_powersetCard.mpr ⟨(erase_subset _ _).trans ht₀,
          by rw [card_erase_of_mem (mem_filter.mp ht).2,ht₁]⟩
      intro T ht R hr' heq
      calc
        T = insert v (T.erase v) := (insert_erase (mem_filter.mp ht).2).symm
        _ = insert v (R.erase v) := congrArg (insert v) heq
        _ = R := insert_erase (mem_filter.mp hr').2
    exact hc.trans (by simpa [card_powersetCard])
  refine le_trans (card_le_card ?_) (packed_degree hr v)
  intro E he
  obtain ⟨hu,hv'⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨(mem_union.mp hu).resolve_right
    (fun he => hv ((mem_powersetCard.mp he).1 hv')),hv'⟩

def extra (m Δ : ℕ) := if m%(Δ+1)=0 then (0:ℕ) else 1

theorem fillTest_copy (hu : UniversalOn G m Δ) :
    ∃ (S R : Finset (Fin n)), S.card = m ∧ R.card = m%(Δ+1) ∧ complete R ⊆ G ∧
      unhit Δ G ∩ S ⊆ R := by
  obtain ⟨M,hm,hn⟩ := many_rows m (show 0 < Δ+1 by omega)
  have hh := holes_size hm
  have hd : (holes M).card = m%(Δ+1) := by
    conv_rhs => rw [←hh,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨σ,hσ⟩ := hu _ (fillTest_simple M) (filled_degree hm (by omega))
  have hc : ∀ S ∈ M, S.map σ ∈ cliques G (Δ+1) := by
    intro S hs
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by rw [card_map,hm.1 _ hs]⟩,?_⟩
    intro E he
    obtain ⟨h,hk⟩ := mem_powersetCard.mp he
    obtain ⟨F,hF,rfl⟩ := subset_map_iff.mp h
    rw [card_map] at hk
    exact hσ (mem_image.mpr ⟨F,mem_union_left _ (mem_biUnion.mpr
      ⟨S,hs,mem_powersetCard.mpr ⟨hF,hk⟩⟩),rfl⟩)
  refine ⟨univ.map σ,(holes M).map σ,by simp,by rw [card_map,hd],?_,?_⟩
  · intro E he
    obtain ⟨h,hk⟩ := mem_powersetCard.mp he
    obtain ⟨F,hF,rfl⟩ := subset_map_iff.mp h
    rw [card_map] at hk
    exact hσ (mem_image.mpr ⟨F,mem_union_right _ (mem_powersetCard.mpr ⟨hF,hk⟩),rfl⟩)
  intro v hv
  obtain ⟨ha,hv'⟩ := mem_inter.mp hv
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hv'
  refine mem_map.mpr ⟨u,mem_sdiff.mpr ⟨hu,?_⟩,rfl⟩
  intro h
  obtain ⟨S,hs,hx⟩ := mem_biUnion.mp h
  exact (mem_sdiff.mp ha).2 (supported (hc S hs) (mem_map.mpr ⟨u,hx,rfl⟩))


end
end Flagship.Containers.Routing.Universality.Pivot
