import LiftProfile

/-!
# Embedding the observed formula and charging occurrences on all coordinates
-/
namespace Flagship.Binary.Lift
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l t s M N K T : ℕ} {p q ε ρ δ α β x y C D R B : ℝ}
variable {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}
open Existential Paper
variable {F G : CNF n} {μ : Law n} {a₀ : Fin l → ℕ} {ζ γ : ℝ}
variable {V V' : Piece n b} {full : Bool}

def plain (b : ℕ) (G : CNF n) : Piece n b :=
  G.image (Finset.map (embedLit n b))

theorem original (G : CNF n) (b : ℕ) : observed (plain b G) = G := by
  ext c
  rw [mem_observed,plain,mem_image]
  constructor
  · rintro ⟨C,hC,he⟩
    rwa [← Finset.map_injective _ he]
  exact fun h => ⟨_,h,rfl⟩

theorem contained (V : Piece n b) : plain b (observed V) ⊆ V := by
  intro c hc
  obtain ⟨c,hm,rfl⟩ := mem_image.mp hc
  exact mem_observed.mp hm

theorem plain_width (hw : width 2 G) : Projected.Width (plain b G) 2 := by
  intro c hc
  obtain ⟨c,hm,rfl⟩ := mem_image.mp hc
  rw [card_map]
  exact hw _ hm

theorem plain_proj (G : CNF n) (b : ℕ) : Projected.Proj (plain b G) = sol G := by
  ext x
  constructor
  · rintro ⟨y,hy⟩ c hc
    obtain ⟨l,hl,he⟩ := hy (c.map (embedLit n b)) (mem_image_of_mem _ hc)
    obtain ⟨l,hm,rfl⟩ := mem_map.mp hl
    exact ⟨l,hm,he⟩
  intro h
  refine ⟨fun _ => false,fun C hc => ?_⟩
  obtain ⟨c,hm,rfl⟩ := mem_image.mp hc
  obtain ⟨l,hl,hv⟩ := h c hm
  exact ⟨_,mem_map.mpr ⟨l,hl,rfl⟩,hv⟩

theorem plain_card (G : CNF n) (b : ℕ) : (plain b G).card = G.card :=
  card_image_of_injective _ (Finset.map_injective _)

theorem plain_slots (G : CNF n) (b : ℕ) :
    Containers.literalCount (plain b G) = Containers.literalCount G := by
  rw [Containers.literalCount,plain,sum_image (Finset.map_injective _).injOn]
  simp [Containers.literalCount]

theorem plain_degree (G : CNF n) (b : ℕ) (l : Fin n × Bool) :
    Containers.literalOcc (plain b G) (Sum.inl l.1,l.2) = degree G l := by
  have he : (plain b G).filter (fun c => (Sum.inl l.1,l.2) ∈ c) =
      plain b (hits G l) := by
    ext C
    constructor
    · intro h
      obtain ⟨hc,hl⟩ := mem_filter.mp h
      obtain ⟨c,hm,rfl⟩ := mem_image.mp hc
      have ht : l ∈ c := by
        change embedLit n b l ∈ c.map (embedLit n b) at hl
        simpa using hl
      exact mem_image.mpr ⟨_,hits_iff.mpr ⟨hm,ht⟩,rfl⟩
    intro h
    obtain ⟨c,hc,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_image_of_mem _ (hits_iff.mp hc).1,
      mem_map.mpr ⟨l,(hits_iff.mp hc).2,rfl⟩⟩
  rw [Containers.literalOcc,he,plain_card]
  rfl

theorem plain_variable (G : CNF n) (b : ℕ) (i : Fin n) :
    Containers.variableOcc (plain b G) (.inl i) = Containers.variableOcc G i := by
  rw [Containers.variableOcc,plain_degree G b (i,true),plain_degree G b (i,false)]
  rfl

/-- Choose either the full cost or just the clauses using no witness coordinate. -/
def bill (full : Bool) (V : Piece n b) : Piece n b :=
  if full then V else plain b (observed V)

theorem bill_plain (G : CNF n) : bill full (plain b G) = plain b G := by
  simp [bill,original]

theorem include_original (full : Bool) (V : Piece n b) :
    plain b (observed V) ⊆ bill full V := by
  unfold bill
  split
  · exact contained V
  exact Subset.rfl

end
end Flagship.Binary.Lift
