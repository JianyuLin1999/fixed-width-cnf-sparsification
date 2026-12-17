import RootCover

/-!
# Counting anchored vertices in components meeting several regions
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

def touched (B : Finset (Patch n)) (F : Host n) :=
  B.filter fun b => (b.zone ∩ vertices F).Nonempty

theorem touched_witness (h : v ∈ vertices F ∩ B₁.biUnion Patch.zone) :
    ∃ b ∈ touched B₁ F, v ∈ b.zone := by
  obtain ⟨hv,hv'⟩ := mem_inter.mp h
  obtain ⟨b,hb,hx⟩ := mem_biUnion.mp hv'
  exact ⟨b,mem_filter.mpr ⟨hb,v,mem_inter.mpr ⟨hx,hv⟩⟩,hx⟩

theorem Roster.touched_size (hr : Roster H G X Y K D ω p B₁) (F : Host n) :
    (vertices F ∩ B₁.biUnion Patch.zone).card ≤ (touched B₁ F).card * K := by
  have he : vertices F ∩ B₁.biUnion Patch.zone ⊆ (touched B₁ F).biUnion Patch.zone :=
    fun _ h => mem_biUnion.mpr (touched_witness h)
  exact (card_le_card he).trans
    (hr.sub (show touched B₁ F ⊆ B₁ from filter_subset ..) Subset.rfl).zones

theorem Roster.touched_bound (hr : Roster H G X Y K D ω p B₁)
    (hf : F ⊆ H) (hh : H ⊆ pairs n) (hw : Whole F) :
    D * (touched B₁ F).card ≤ D + 2*F.card := by
  have h₀ := hf.trans hh
  have h₁ : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) ((vertex_two hw.1 h₀).trans
    (by simpa using card_le_card (subset_univ (vertices F))))
  let _ : Nonempty (Fin n) := ⟨⟨0,h₁⟩⟩
  have he : ∀ b ∈ touched B₁ F, ∃ x, x ∈ b.zone ∩ vertices F :=
    fun _ h => (mem_filter.mp h).2
  choose! f h using he
  have hx (b) (hb : b ∈ touched B₁ F) (c) (hc : c ∈ touched B₁ F)
      (h' : f c ∈ reach F (f b) (D+D)) : b = c := by
    by_contra hne
    exact (hr.cross b (mem_filter.mp hb).1 c (mem_filter.mp hc).1 hne).1
      (f b) (mem_inter.mp (h b hb)).1 (f c) (mem_inter.mp (h c hc)).1
      (sub_reach hf _ _ h')
  have hi : Set.InjOn f ↑(touched B₁ F) := fun b hb c hc he =>
    hx _ hb _ hc (by rw [he];exact self_reach ..)
  have hs : separated F ((touched B₁ F).image f) D := by
    intro x hx' y hy h'
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx'
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
    exact congrArg _ (hx b hb c hc h')
  have hv : (touched B₁ F).image f ⊆ vertices F := image_subset_iff.mpr
    fun b hb => (mem_inter.mp (h b hb)).2
  have ht := whole_sep hw hs hv
  rw [card_image_of_injOn hi] at ht
  exact ht.trans (Nat.add_le_add_left (vertex_bound h₀) _)

theorem Roster.sparse_touches (hr : Roster H G X Y K D ω p B₁)
    (hf : F ⊆ H) (hh : H ⊆ pairs n) (hw : Whole F) (hd : 4*L*K ≤ D)
    (ht : 2 ≤ (touched B₁ F).card) :
    L * (vertices F ∩ B₁.biUnion Patch.zone).card ≤ F.card := by
  have h₁ := hr.touched_bound hf hh hw
  have h₂ : D*2 ≤ D*(touched B₁ F).card := Nat.mul_le_mul_left _ ht
  have h₃ := Nat.mul_le_mul_right (touched B₁ F).card hd
  have h₄ := Nat.mul_le_mul_left L (hr.touched_size F)
  linarith

end
end Flagship.Containers.Routing.Universality.Pivot
