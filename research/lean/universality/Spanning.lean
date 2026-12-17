import AfterFirst

/-!
# Labelled spanning graphs and copies under vertex permutations
-/
namespace Flagship.Containers.Routing.Universality
open Finset Function Fragments Sprinkle Filter
open scoped Classical Topology
noncomputable section
variable {n i j k l m Δ : ℕ} {p q x y z u a b d t δ ρ α ε ω : ℝ}

abbrev Host (n : ℕ) := Graph (Fin n)

def pairs (n : ℕ) : Host n := powersetCard 2 univ

def Deg (H : Host n) (Δ : ℕ) : Prop :=
  ∀ v : Fin n, (H.filter (fun E => v ∈ E)).card ≤ Δ

def vertices (F : Host n) := F.biUnion id

def One (H : Host n) (ρ : ℝ) : Prop :=
  ∀ F ⊆ H, F.Nonempty → (F.card:ℝ) ≤ ρ * ((vertices F).card - (1:ℝ))

def Sufficient (H : Host n) (ω p : ℝ) : Prop :=
  ∀ F ⊆ H, F.Nonempty → (n:ℝ) * (ω^8)^F.card ≤ (n:ℝ)^(vertices F).card * p^F.card

def family (n Δ : ℕ) (P : Host n → Prop) :=
  (pairs n).powerset.filter fun H => Deg H Δ ∧ P H

def relabel (H : Host n) (σ : Equiv.Perm (Fin n)) : Host n :=
  H.image fun E => E.map σ.toEmbedding

def copies (H : Host n) : Finset (Host n) :=
  univ.image (relabel H)

def Universal (G : Host n) (Δ : ℕ) (ρ : ℝ) : Prop :=
  ∀ H : Host n, H ⊆ pairs n → Deg H Δ → One H ρ →
    ∃ σ : Equiv.Perm (Fin n), relabel H σ ⊆ G

theorem copy_edges {P : Host n → Prop} {H G : Host n}
    (hh : H ∈ family n Δ P) (hg : G ∈ copies H) : G ⊆ pairs n := by
  obtain ⟨σ,_,rfl⟩ := mem_image.mp hg
  intro U hu
  obtain ⟨E,he,rfl⟩ := mem_image.mp hu
  have hk := (mem_powersetCard.mp (mem_powerset.mp (mem_filter.mp hh).1 he)).2
  exact mem_powersetCard.mpr ⟨subset_univ _,by simp [hk]⟩

theorem failure (n Δ : ℕ) (ρ : ℝ) :
    (fun G : Host n => mark (¬Universal G Δ ρ)) =
      misses (family n Δ (fun H => One H ρ)) copies := by
  funext G
  unfold mark misses
  have h : ¬Universal G Δ ρ ↔ ∃ H ∈ family n Δ (fun H => One H ρ), Legal (copies H) G := by
    simp [Universal,Legal,copies,family]
    aesop
  simp [h]

end
end Flagship.Containers.Routing.Universality
