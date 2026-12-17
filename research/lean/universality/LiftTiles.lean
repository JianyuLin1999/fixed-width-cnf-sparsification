import LiftShuffle

/-!
# Repairing a smaller hole with a disjoint reserve packing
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


variable {M N : Host n}

theorem rotate_tiles (h : Tiles H d N) (σ : Equiv.Perm (Fin n)) :
    Tiles (relabel H σ) d (relabel N σ) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro U hu
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hu
    exact (card_map ..).trans (h.1.1 _ ht)
  · intro U hu V hv v hv₁ hv₂
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hu
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hv
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hv₁
    obtain ⟨u',hu',he⟩ := mem_map.mp hv₂
    obtain rfl := σ.toEmbedding.injective he
    rw [h.1.2 _ hs _ ht _ hu hu']
  intro E he
  obtain ⟨S,hs,hE⟩ := mem_biUnion.mp he
  obtain ⟨R,hr,rfl⟩ := mem_image.mp hs
  obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp hE
  obtain ⟨F,hF,rfl⟩ := subset_map_iff.mp h₁
  rw [card_map] at h₂
  exact mem_image.mpr ⟨F,h.2 (mem_biUnion.mpr ⟨R,hr,mem_powersetCard.mpr ⟨hF,h₂⟩⟩),rfl⟩

theorem rotate_vertices (N : Host n) (σ : Equiv.Perm (Fin n)) :
    vertices (relabel N σ) = (vertices N).map σ.toEmbedding := by
  ext v
  constructor
  · intro hv
    obtain ⟨S,hs,hv⟩ := mem_biUnion.mp hv
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hs
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hv
    exact mem_map.mpr ⟨u,supported ht hu,rfl⟩
  intro hv
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hv
  obtain ⟨S,hs,hu⟩ := mem_biUnion.mp hu
  exact supported (mem_image.mpr ⟨S,hs,rfl⟩) (mem_map.mpr ⟨u,hu,rfl⟩)

theorem combine_tiles (ha : available G d (S ∪ vertices N))
    (hb : Tiles H d N) (hd : Disjoint (vertices N) S) :
    available (G ∪ H) d S := by
  obtain ⟨M,hm,hh⟩ := ha
  have hd' : Disjoint (vertices M) (vertices N) := by
    refine disjoint_left.mpr fun v hv hn => ?_
    have hv' : v ∈ holes M := hh.symm ▸ mem_union_right S hn
    exact (Finset.mem_sdiff.mp hv').2 hv
  have h₁ : Tiles (G ∪ H) d M := ⟨hm.1,hm.2.trans subset_union_left⟩
  have h₂ : Tiles (G ∪ H) d N := ⟨hb.1,hb.2.trans subset_union_right⟩
  refine ⟨M ∪ N,h₁.join h₂ hd',?_⟩
  rw [show holes (M ∪ N) = holes M \ vertices N by
    ext x; simp only [holes,union_vertices,Finset.mem_sdiff,Finset.mem_union];tauto,hh]
  ext v
  simp only [Finset.mem_sdiff,Finset.mem_union]
  exact ⟨fun h => h.1.resolve_right h.2,fun h => ⟨Or.inl h,fun h' => disjoint_left.mp hd h' h⟩⟩

def reserve (H : Host n) (d k : ℕ) : Prop := ∃ M, Tiles H d M ∧ k ≤ M.card

theorem large_extension (hp : reserve H d k) (hd : 0 < d)
    (ht : s+t*d = k) (hs : S.card = s) :
    ∃ U : Finset (Fin n), U.card = k ∧ ∀ σ : Equiv.Perm (Fin n),
      available G d (U.map σ.toEmbedding) →
        available (G ∪ relabel H σ) d (S.map σ.toEmbedding) := by
  obtain ⟨M,hM,hm⟩ := hp
  have h₀ : t ≤ (M \ hits M S).card := by
    rw [card_sdiff_of_subset (show hits M S ⊆ M from filter_subset ..)]
    have := hits_size hM.1 S
    have := Nat.le_mul_of_pos_right t hd
    omega
  obtain ⟨N,hn⟩ := powersetCard_nonempty.mpr h₀
  obtain ⟨hN,hn⟩ := mem_powersetCard.mp hn
  have h := hM.sub (hN.trans sdiff_subset)
  have h' := leftover_disjoint hN
  refine ⟨S ∪ vertices N,?_,?_⟩
  · rw [card_union_of_disjoint h'.symm,hs,volume h.1,hn,ht]
  intro σ ha
  rw [map_union,←rotate_vertices] at ha
  refine combine_tiles ha (rotate_tiles h σ) ?_
  rw [rotate_vertices,Finset.disjoint_map]
  exact h'


end
end Flagship.Containers.Routing.Universality.Pivot
