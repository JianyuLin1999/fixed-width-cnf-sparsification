import SpectrumCount

/-!
# Joining covers supported on disjoint systems
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

theorem Pure.rename (h : Pure H W w T B) (e : V ↪ I)
    {u : I → ℝ} (he : ∀ v, u (e v) = w v) :
    Pure (renamed e H) (W.map e) u T (B.map e) := by
  refine ⟨map_subset_map.mpr h.1,?_,touches.mpr ?_⟩
  · simpa only [sum_map,he] using h.2.1
  intro F hf
  obtain ⟨E,he,rfl⟩ := mem_image.mp hf
  obtain ⟨v,hv,hv'⟩ := touches.mp h.2.2 E he
  exact ⟨_,mem_map_of_mem _ hv,mem_map_of_mem _ hv'⟩

theorem Pure.combine (hb : Pure H W w a B) (hd : Pure G U w b D)
    (hs : Disjoint W U) : Pure (H ∪ G) (W ∪ U) w (a+b) (B ∪ D) := by
  refine ⟨union_subset_union hb.1 hd.1,?_,touches.mpr ?_⟩
  · rw [sum_union (hs.mono hb.1 hd.1),hb.2.1,hd.2.1]
  intro E he
  rcases mem_union.mp he with h|h
  · obtain ⟨v,hv,hv'⟩ := touches.mp hb.2.2 E h
    exact ⟨v,hv,mem_union_left _ hv'⟩
  obtain ⟨v,hv,hv'⟩ := touches.mp hd.2.2 E h
  exact ⟨v,hv,mem_union_right _ hv'⟩

omit [DecidableEq V] [DecidableEq I] in
theorem separate_sides (W : Finset V) (U : Finset I) :
    Disjoint (W.map (Embedding.inl : V ↪ V ⊕ I)) (U.map Embedding.inr) := by
  rw [disjoint_left]
  intro x hx hy
  obtain ⟨i,_,rfl⟩ := mem_map.mp hx
  obtain ⟨j,_,h⟩ := mem_map.mp hy
  cases h

theorem prod_inj {f : Fin m → Finset V} {g : Fin n → Finset I}
    (hi : Injective f) (hj : Injective g) :
    Injective (fun a : Fin m × Fin n =>
      (f a.1).map (Embedding.inl : V ↪ V ⊕ I) ∪ (g a.2).map Embedding.inr) := by
  have hl (v : V) : (Embedding.inl : V ↪ V ⊕ I) v = Sum.inl v := rfl
  have hr (v : I) : (Embedding.inr : I ↪ V ⊕ I) v = Sum.inr v := rfl
  intro a b he
  refine Prod.ext (hi ?_) (hj ?_)
  · ext v
    have h := congrArg (fun L => Sum.inl v ∈ L) he
    simpa [hl,hr] using h
  ext v
  have h := congrArg (fun L => Sum.inr v ∈ L) he
  simpa [hl,hr] using h

end
end Flagship.Containers.Routing.Precision.Spectrum
