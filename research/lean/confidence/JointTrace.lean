import OmitStop

/-!
# Summing over the fibers of a trace restriction
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset
open scoped Classical
noncomputable section
universe u v z
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W : Finset V} {f : I → Finset V} {P Q J : Finset I} {i : I} {r : ℕ}

def traceKey (W : Finset V) (f : I → Finset V) (J : Finset I) (i j : I) : Finset V :=
  (living W f J \ f i) \ f j

/-- Nonempty classes of labels with the same omissions outside the chosen cover. -/
def traceParts (W : Finset V) (f : I → Finset V) (J : Finset I) (i : I) :
    Finset (Finset I) :=
  (J.image (traceKey W f J i)).image fun t => J.filter fun j => traceKey W f J i j = t

theorem traceParts_info (hp : P ∈ traceParts W f J i) :
    P.Nonempty ∧ P ⊆ J ∧ ∀ j ∈ P, ∀ k ∈ P,
      (living W f J \ f i) \ f j = (living W f J \ f i) \ f k := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
  exact ⟨⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩,filter_subset _ _,fun _ h _ h' =>
    (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm⟩

theorem traceParts_living (hp : P ∈ traceParts W f J i) : living W f P ⊆ f i := by
  obtain ⟨_,hs,he⟩ := traceParts_info hp
  intro v hv
  by_contra ht
  have hq := (mem_filter.mp hv).2
  obtain ⟨j,hj⟩ := hq.ne
  obtain ⟨h₁,h₂⟩ := mem_omissions.mp hj
  obtain ⟨k,hk,hk'⟩ := hq.some_out
  have hf : v ∈ (living W f J \ f i) \ f j :=
    mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨living_sub hs hv,ht⟩,h₂⟩
  rw [he j h₁ k hk] at hf
  exact hk' (mem_omissions.mpr ⟨hk,(mem_sdiff.mp hf).2⟩)

theorem TracePath.part (hp : TracePath W f J r P) (hi : i ∈ P)
    (hq : Q ∈ traceParts W f P i) : TracePath W f J (r+1) Q :=
  hp.step hi (traceParts_info hq).2.1 (traceParts_info hq).2.2

theorem traceParts_sum_fiberwise (W : Finset V) (f : I → Finset V) (J : Finset I) (i : I)
    {M : Type z} [AddCommMonoid M] (g : I → M) :
    (∑ P ∈ traceParts W f J i, ∑ j ∈ P, g j) = ∑ j ∈ J, g j := by
  unfold traceParts
  rw [sum_image]
  · exact sum_fiberwise_of_maps_to (g:=traceKey W f J i)
      (fun _ hj => mem_image_of_mem _ hj) g
  intro t ht u _ he
  obtain ⟨j,hj,hjt⟩ := mem_image.mp ht
  have hm : j ∈ J.filter fun y => traceKey W f J i y = t := mem_filter.mpr ⟨hj,hjt⟩
  dsimp only at he
  rw [he] at hm
  exact hjt.symm.trans (mem_filter.mp hm).2

theorem traceParts_sum (W : Finset V) (f : I → Finset V) (J : Finset I) (i : I) :
    (∑ P ∈ traceParts W f J i, P.card) = J.card := by
  simpa using traceParts_sum_fiberwise W f J i (fun _ => (1 : ℕ))

theorem traceParts_sum_le {M : Type z} [AddCommMonoidWithOne M] [Preorder M] [AddLeftMono M]
    {F : Finset I → M} (h : ∀ P ∈ traceParts W f J i, (P.card : M) ≤ F P) :
    (J.card : M) ≤ ∑ P ∈ traceParts W f J i, F P := by
  have he := sum_le_sum h
  rwa [← Nat.cast_sum, traceParts_sum] at he

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
