import AnchorLight

/-!
# A completion avoiding all the proposed missing-edge constraints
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

variable {ν : Fin n → Fin m} {ι : Fin m → Fin n} {u₀ : Fin m}
variable {Λ Γ : Finset (Host n)} {I : Finset (Ticket n m)}

def assembled (W : Finset (Fin n)) (e : Fin n → Fin n)
    (ι : Fin m → Fin n) (f : Fin n → Fin m) (v : Fin n) :=
  if v ∈ W then e v else ι (f v)

theorem Coordinates.assemble (hh : Coordinates W e ν ι) (hi : Set.InjOn e W)
    (hf : Set.InjOn f ↑(univ \ W)) : continues W e (assembled W e ι f) := by
  refine ⟨?_,fun _ hx => if_pos hx⟩
  intro x y h
  by_cases hx : x ∈ W <;> by_cases hy : y ∈ W <;> simp only [assembled,hx,hy,if_true,if_false] at h
  · exact hi hx hy h
  · exact (hh.free (f y) (h ▸ mem_image_of_mem e hx)).elim
  · exact (hh.free (f x) (h.symm ▸ mem_image_of_mem e hy)).elim
  exact hf (mem_sdiff.mpr ⟨mem_univ _,hx⟩) (mem_sdiff.mpr ⟨mem_univ _,hy⟩)
    (hh.cancel.injective h)

theorem Coordinates.forbid (hh : Coordinates W e ν ι)
    (h : assembled W e ι f ∈ permits W e C H) (z : Fin n) :
    ∃ i ∈ anchoredBlock z W e ν C H, fixedAt i.1 i.2 f := by
  let g := cutMap z (vertices C) (assembled W e ι f)
  have hg : g ∈ sightings z W e C H := mem_image_of_mem _ h
  refine ⟨_,mem_image_of_mem _ hg,?_⟩
  intro v hv
  obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
  change f v = ν (cutMap z (vertices C) (assembled W e ι f) v)
  rw [cut_at hv,assembled,if_neg hv',hh.cancel]

theorem FeasibleAnchor.avoid (ha : FeasibleAnchor H G X W e Δ m ω p)
    (hΛ : PaidList Λ W e H G (p/ω^6)) :
    ∃ f : Fin n → Fin n, continues W e f ∧ ∀ C ∈ Λ, ¬respects C H f := by
  obtain ⟨ν,ι,hh⟩ := free_coordinates ha.start.inj ha.count ha.free
  let z : Fin n := ⟨0,ha.nonempty⟩
  obtain ⟨f,hf,hg⟩ := permutation_lll ha.free ha.count (hΛ.support ha.start z ν)
    (ha.light hΛ hh z)
  have h₀ := hh.assemble ha.start.inj hf
  refine ⟨_,h₀,?_⟩
  intro C hc h
  have he : assembled W e ι f ∈ permits W e C H := mem_filter.mpr ⟨mem_univ _,h₀,h⟩
  obtain ⟨i,hi,ht⟩ := hh.forbid he z
  exact hg _ (mem_biUnion.mpr ⟨C,hc,hi⟩) ht

theorem hit_permutation (h : Fragments.Covers Λ (rest (copies H) G)) (hf : Injective e') :
    ∃ C ∈ Λ, respects C H e' := by
  let σ := Equiv.ofBijective e' ⟨hf,Finite.injective_iff_surjective.mp hf⟩
  have he : relabel H σ.symm \ G ∈ rest (copies H) G :=
    mem_image.mpr ⟨_,mem_image_of_mem _ (mem_univ σ.symm),rfl⟩
  obtain ⟨C,hc,hs⟩ := h.1 _ he
  refine ⟨C,hc,fun E he => ?_⟩
  obtain ⟨F,hF,rfl⟩ := mem_image.mp (mem_sdiff.mp (hs he)).1
  rw [map_eq_image,image_image]
  have hu : e' ∘ ⇑σ.symm.toEmbedding = id := funext fun v => σ.apply_symm_apply v
  rw [hu,image_id];exact hF

end
end Flagship.Containers.Routing.Universality.Pivot
