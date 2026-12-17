import AnchorForest

/-!
# Tickets and the free coordinates of an anchored permutation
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

structure Coordinates (W : Finset (Fin n)) (e : Fin n → Fin n) (ν : Fin n → Fin m)
    (ι : Fin m → Fin n) : Prop where
  free : ∀ u, ι u ∉ W.image e
  cancel : LeftInverse ν ι
  expand : ∀ v ∉ W.image e, ι (ν v) = v

theorem free_coordinates (hi : Set.InjOn e W) (hw : (univ \ W).card = m) (hm : 0 < m) :
    ∃ ν : Fin n → Fin m, ∃ ι, Coordinates W e ν ι := by
  have h : (univ \ W.image e).card = m := by
    rw [card_sdiff_of_subset (subset_univ _),card_image_of_injOn hi]
    rwa [card_sdiff_of_subset (subset_univ _)] at hw
  obtain ⟨ν,hν⟩ := space_exists h hm
  obtain ⟨ι,_,h₁,h₂,h₃⟩ := inverse_on h (mem_filter.mp hν).2
  exact ⟨ν,ι,fun u => (mem_sdiff.mp (h₁ u)).2,h₂,
    fun v hv => h₃ v (mem_sdiff.mpr ⟨mem_univ _,hv⟩)⟩

def anchoredBlock (z : Fin n) (W : Finset (Fin n)) (e : Fin n → Fin n)
    (ν : Fin n → Fin m) (C H : Host n) : Finset (Ticket n m) :=
  (sightings z W e C H).image (fun f => (vertices C \ W, ν ∘ f))

theorem anchoredBill (z : Fin n) (W : Finset (Fin n)) (e : Fin n → Fin n)
    (ν : Fin n → Fin m) (C H : Host n) (P : Ticket n m → Prop) :
    bill P (anchoredBlock z W e ν C H) ≤
      ((sightings z W e C H).filter (fun f => P (vertices C \ W,ν ∘ f))).card *
        fee m (vertices C \ W).card := by
  let I := anchoredBlock z W e ν C H
  have he : (I.filter P) ⊆ ((sightings z W e C H).filter
      (fun f => P (vertices C \ W,ν ∘ f))).image (fun f => (vertices C \ W,ν ∘ f)) := by
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hi
    exact mem_image.mpr ⟨f,mem_filter.mpr ⟨hf,h⟩,rfl⟩
  have hx (i) (hi : i ∈ I.filter P) : fee m i.1.card = fee m (vertices C \ W).card := by
    obtain ⟨f,_,rfl⟩ := mem_image.mp (mem_filter.mp hi).1
    rfl
  rw [bill,←sum_filter,sum_congr rfl hx,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card he).trans card_image_le))
    (by unfold fee;positivity)

theorem Coordinates.restrict (h : Coordinates W e ν ι) (z : Fin n) (C H : Host n)
    (u : Fin m) :
    (sightings z W e C H).filter (fun f => atRan u (vertices C \ W,ν ∘ f)) ⊆
    (sightings z W e C H).filter (fun f => ι u ∈ (vertices C).image f) := by
  intro g hg
  obtain ⟨hg,hu⟩ := mem_filter.mp hg
  refine mem_filter.mpr ⟨hg,?_⟩
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hg
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
  obtain ⟨hv,ht⟩ := mem_sdiff.mp hv
  have he := (mem_filter.mp hf).2.1
  refine mem_image.mpr ⟨v,hv,?_⟩
  simp only [comp_apply,cut_at hv,h.expand _ (mt he.range.mp ht)]

end
end Flagship.Containers.Routing.Universality.Pivot
