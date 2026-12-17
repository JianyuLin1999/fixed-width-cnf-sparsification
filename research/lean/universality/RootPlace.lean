import RootClosure

/-!
# Combining local injections and controlling all internal edges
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

variable {K L M c : ℕ} {X Y Z : Finset (Fin n)} {e e' : Fin n → Fin n}
variable {R Q : Finset (Fin n → Fin n)} {o v' r' t' : Fin n}

variable {B₁ B₂ B₃ : Finset (Patch n)} {b₁ b₂ : Patch n}
variable {𝒯 : Finset (Finset (Fin n))}

theorem Roster.merge_maps (hr : Roster H G X Y K D ω p B₁) :
    ∃ f : Fin n → Fin n, ∀ b ∈ B₁, ∀ v ∈ b.zone, f v = b.map v := by
  have h : ∀ v : Fin n, ∃ y : Fin n, ∀ b ∈ B₁, v ∈ b.zone → y = b.map v := by
    intro v
    by_cases hv : v ∈ B₁.biUnion Patch.zone
    · obtain ⟨b,hb,hx⟩ := mem_biUnion.mp hv
      refine ⟨b.map v,fun c hc hy => ?_⟩
      by_cases he : b = c
      · rw [he]
      exact (disjoint_left.mp (hr.cross _ hb _ hc he).1.disj hx hy).elim
    exact ⟨v,fun c hc hy => (hv (mem_biUnion.mpr ⟨c,hc,hy⟩)).elim⟩
  choose f hf using h
  exact ⟨f,fun b hb v hv => hf v b hb hv⟩

structure Placed (H G : Host n) (X U : Finset (Fin n)) (e : Fin n → Fin n) (ω p : ℝ) : Prop where
  inj : Set.InjOn e U
  inside : pushGraph (innerEdges H U) e ⊆ G
  cover : X ⊆ U.image e
  inward : ∀ v ∈ U, e v ∈ X → stepSet H v ⊆ U
  closed : closedZone H ω p U

theorem Roster.place (hr : Roster H G X Y K D ω p B₁) (hd : 0 < D) (hh : H ⊆ pairs n)
    (hx : X ⊆ B₁.biUnion Patch.site) (hs : closedZone H ω p (B₁.biUnion Patch.zone)) :
    ∃ f : Fin n → Fin n, Placed H G X (B₁.biUnion Patch.zone) f ω p := by
  obtain ⟨f,hf⟩ := hr.merge_maps
  refine ⟨f,?_,?_,?_,?_,hs⟩
  · intro v hv u hu he
    obtain ⟨b,hb,hv⟩ := mem_biUnion.mp hv
    obtain ⟨c,hc,hu⟩ := mem_biUnion.mp hu
    rw [hf b hb v hv,hf c hc u hu] at he
    by_cases h : b = c
    · subst c
      exact (hr.valid b hb).inj hv hu he
    exact (disjoint_left.mp (hr.cross _ hb _ hc h).2 (mem_image_of_mem _ hv)
      (mem_image.mpr ⟨u,hu,he.symm⟩)).elim
  · intro E he
    obtain ⟨A,ha,rfl⟩ := mem_image.mp he
    obtain ⟨ha,hu⟩ := mem_filter.mp ha
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by rw [(mem_powersetCard.mp (hh ha)).2];decide)
    obtain ⟨b,hb,hv⟩ := mem_biUnion.mp (hu hx)
    have hh : A ⊆ b.zone := by
      intro y hy
      obtain ⟨c,hc,hz⟩ := mem_biUnion.mp (hu hy)
      by_cases h : b = c
      · rwa [h]
      have h' : y ∈ reach H x 1 := by
        simpa [reach] using (show y ∈ stepSet H x from mem_step.mpr (.inr ⟨A,ha,hx,hy⟩))
      exact ((hr.cross _ hb _ hc h).1 x hv y hz (deeper (by omega) _ _ h')).elim
    exact (hr.valid _ hb).respects (mem_image.mpr
      ⟨A,mem_filter.mpr ⟨ha,hh⟩,image_congr fun v hv => (hf _ hb v (hh hv)).symm⟩)
  · intro v hv
    obtain ⟨b,hb,hv⟩ := mem_biUnion.mp (hx hv)
    obtain ⟨x,hh,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨x,mem_biUnion.mpr ⟨b,hb,hh⟩,hf b hb x hh⟩
  intro v hv ht y hy
  obtain ⟨b,hb,hv⟩ := mem_biUnion.mp hv
  rw [hf _ hb _ hv] at ht
  exact mem_biUnion.mpr ⟨b,hb,(hr.valid _ hb).inward v hv ht hy⟩

end
end Flagship.Containers.Routing.Universality.Pivot
