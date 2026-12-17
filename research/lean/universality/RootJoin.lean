import RootTiles

/-!
# Joining disjoint pre-embeddings and adjoining one patch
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

theorem Roster.join (h₁ : Roster H G X Y K D ω p B₁)
    (h₂ : Roster H G X (Y ∪ B₁.biUnion Patch.zone) K D ω p B₂)
    (hd : Disjoint (B₁.biUnion Patch.site) (B₂.biUnion Patch.site)) :
    Roster H G X Y K D ω p (B₁ ∪ B₂) := by
  have h₃ := h₂.sub Subset.rfl (show Y ⊆ _ from subset_union_left)
  refine ⟨?_,?_,?_⟩
  · intro b hb
    exact (mem_union.mp hb).elim (h₁.valid b) (h₃.valid b)
  · intro b hb
    exact (mem_union.mp hb).elim (h₁.away b) (h₃.away b)
  have he (b) (hb : b ∈ B₂) (c) (hc : c ∈ B₁) :
      farFrom H D b.zone c.zone ∧ Disjoint c.site b.site :=
    ⟨(h₂.away b hb).sub Subset.rfl fun _ h => mem_union_right _ (mem_biUnion.mpr ⟨c,hc,h⟩),
      disjoint_left.mpr fun _ h h' => disjoint_left.mp hd (mem_biUnion.mpr ⟨c,hc,h⟩)
        (mem_biUnion.mpr ⟨b,hb,h'⟩)⟩
  intro b hb c hc h
  rcases mem_union.mp hb with hb|hb <;> rcases mem_union.mp hc with hc|hc
  · exact h₁.cross b hb c hc h
  · exact ⟨(he c hc b hb).1.swap,(he c hc b hb).2⟩
  · exact ⟨(he b hb c hc).1,(he b hb c hc).2.symm⟩
  exact h₃.cross b hb c hc h

theorem Roster.add_one (h₁ : Roster H G X Y K D ω p B₁)
    (h₂ : SoundPatch H G X K ω p b₁) (ha : farFrom H D b₁.zone (Y ∪ B₁.biUnion Patch.zone))
    (hd : Disjoint b₁.site (B₁.biUnion Patch.site)) :
    Roster H G X Y K D ω p (insert b₁ B₁) := by
  have h : Roster H G X (Y ∪ B₁.biUnion Patch.zone) K D ω p {b₁} :=
    ⟨by simpa, by simpa, by simp⟩
  simpa [union_comm B₁] using h₁.join h (by simpa using hd.symm)

theorem choose_center (hh : H ⊆ pairs n) (hd : Deg H Δ)
    (h : Y.card * (2*Δ+1)^(D+D+i) < n) :
    ∃ o : Fin n, farFrom H D (reach H o i) Y := by
  let Z := Y.biUnion fun y => reach H y (D+D+i)
  have he : Z.card < (univ : Finset (Fin n)).card := by
    rw [card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt (card_biUnion_le_card_mul _ _ _ fun y _ => reach_card hh hd y _) h
  obtain ⟨o,_,ho⟩ := exists_of_ssubset (show Z ⊂ univ from
    ⟨subset_univ _,fun h => not_le_of_gt he (card_le_card h)⟩)
  exact ⟨o,fun v hv y hy h => ho (mem_biUnion.mpr
    ⟨y,hy,reach_extend (reach_rev h) (reach_rev hv)⟩)⟩

theorem patch_of_guarded (hh : o ∈ W) (hc : closedZone H ω p W)
    (hs : reach H o (L+L+1) ⊆ W) (hk : W.card ≤ K)
    (hg : guarded W (innerEdges H W) o L G X U T) :
    ∃ b : Patch n, SoundPatch H G X K ω p b ∧ b.zone = W ∧ b.root ∈ U ∧ b.tail ⊆ T := by
  obtain ⟨f,hf,he,hd⟩ := hg
  obtain ⟨hi,hu,ht,_⟩ := (mem_filter.mp hf).2
  refine ⟨⟨f o,W,f⟩,⟨mem_image_of_mem f hh,hk,hc,hi,he,?_⟩,rfl,hu,?_⟩
  · intro v hv hx y hy
    by_cases h : v ∈ reach (innerEdges H W) o (L+L)
    · apply hs
      rw [reach]
      exact mem_biUnion.mpr ⟨v,sub_reach (inner_sub H W) _ _ h,hy⟩
    exact (disjoint_left.mp hd (mem_image_of_mem f (mem_sdiff.mpr ⟨hv,h⟩)) hx).elim
  intro y hy
  obtain ⟨hne,h⟩ := mem_erase.mp hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact ht _ hx (fun h => hne (congrArg f h))

end
end Flagship.Containers.Routing.Universality.Pivot
