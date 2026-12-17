import LiftTransfer

/-!
# The clique-factor input only involves ordinary random graphs on divisible orders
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

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}


variable {N : Host m}

theorem push_tiles (h : Tiles J d N) (σ : Fin m ↪ Fin n) :
    Tiles (J.image (Finset.map σ)) d (N.image (Finset.map σ)) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro U hu
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hu
    exact (card_map ..).trans (h.1.1 _ ht)
  · intro U hu V hv v hv₁ hv₂
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hu
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hv
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hv₁
    obtain ⟨u',hu',he⟩ := mem_map.mp hv₂
    obtain rfl := σ.injective he
    rw [h.1.2 _ hs _ ht _ hu hu']
  intro E he
  obtain ⟨S,hs,hE⟩ := mem_biUnion.mp he
  obtain ⟨R,hr,rfl⟩ := mem_image.mp hs
  obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp hE
  obtain ⟨F,hF,rfl⟩ := subset_map_iff.mp h₁
  rw [card_map] at h₂
  exact mem_image.mpr ⟨F,h.2 (mem_biUnion.mpr ⟨R,hr,mem_powersetCard.mpr ⟨hF,h₂⟩⟩),rfl⟩

theorem tile_vertices_map (N : Host m) (σ : Fin m ↪ Fin n) :
    vertices (N.image (Finset.map σ)) = (vertices N).map σ := by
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


theorem embed_onto (h : T.card = m) :
    ∃ σ : Fin m ↪ Fin n, univ.map σ = T := by
  let e := (equivFinOfCardEq h).symm
  let σ : Fin m ↪ Fin n := ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective⟩
  refine ⟨σ,eq_of_subset_of_card_le ?_ (by rw [card_map,card_univ,Fintype.card_fin,h])⟩
  intro v hv
  obtain ⟨u,_,rfl⟩ := mem_map.mp hv
  exact (e u).property

theorem push_factor (σ : Fin m ↪ Fin n) (he : univ.map σ = univ \ S)
    (hf : available J d ∅) :
    available (J.image (Finset.map σ)) d S := by
  obtain ⟨M,hM,hm⟩ := hf
  have hv : vertices M = univ :=
    eq_univ_of_forall (fun v => (sdiff_eq_empty_iff_subset.mp hm) (mem_univ v))
  refine ⟨_,push_tiles hM σ,?_⟩
  rw [holes,tile_vertices_map,hv,he]
  ext v
  simp

def factorFailure (m d : ℕ) (p : ℝ) :=
  coin (pairs m) p fun G => mark (¬available G d ∅)

theorem from_factor (hp : 0 ≤ p) (hp' : p ≤ 1) (hs : S.card = k) (d : ℕ) :
    (coin (pairs n) p fun G => mark (¬available G d S)) ≤ factorFailure (n-k) d p := by
  obtain ⟨σ,hσ⟩ := embed_onto (show (univ \ S).card = n-k by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hs])
  have hl : (pairs (n-k)).image (Finset.map σ) ⊆ pairs n := by
    intro U hu
    obtain ⟨V,hV,rfl⟩ := mem_image.mp hu
    exact mem_powersetCard.mpr ⟨subset_univ _,(card_map ..).trans (mem_powersetCard.mp hV).2⟩
  have ha : Antitone (fun G => mark (¬available G d S)) := by
    intro G H hh
    refine mark_order (mt ?_)
    rintro ⟨M,hM,hm⟩
    exact ⟨M,⟨hM.1,hM.2.trans hh⟩,hm⟩
  refine le_trans (coin_more hp hp' ha hl) ?_
  rw [coin_push (Finset.map_injective σ)]
  exact coin_mono hp hp' (fun _ _ => mark_order (mt (push_factor σ hσ)))

/-- The ordinary qualitative upper side of the clique-factor threshold.
There is no convergence rate in this input. -/
def CliqueInput (Δ : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ y : ℝ, 0 < y → ∀ᶠ m : ℕ in atTop, Δ+1 ∣ m →
    factorFailure m (Δ+1) ((1+ε)*critical m Δ) ≤ y


end
end Flagship.Containers.Routing.Universality.Pivot
