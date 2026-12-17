import PivotNear

/-!
# Avoiding short pairs among the replacement vertices
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

variable {z₀ t₀ : Fin m} {I I' : Finset (Ticket n m)} {L : Finset (Host n)}


theorem singleton_parts (E : Finset (Fin n)) : Parts ({E} : Host n) 1 := by
  refine Parts.one ⟨singleton_nonempty _,?_⟩
  simp [vertices]
  intro T hs hn he
  obtain ⟨x,hx⟩ := hn
  exact ⟨⟨x,hs hx,hx⟩,exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hs,he⟩)⟩

def short (z : Fin m) (J : Host m) (D : ℕ) (T : Finset (Fin n)) :=
  (powersetCard 2 T).biUnion (fun E => block z (near J D) ({E} : Host n))

theorem short_support (ht : T ⊆ W) {i : Ticket n m} (hi : i ∈ short z₀ J D T) :
    i.1.Nonempty ∧ i.1 ⊆ W := by
  obtain ⟨E,he,hi⟩ := mem_biUnion.mp hi
  obtain ⟨g,_,rfl⟩ := mem_image.mp hi
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp he
  simpa [vertices] using (show E.Nonempty ∧ E ⊆ W from
    ⟨card_pos.mp (by omega),hs.trans ht⟩)

theorem short_separates
    (h : ∀ i ∈ short z₀ J D T, ¬fixedAt i.1 i.2 f) :
    separated J (T.image f) D := by
  intro u hu v hv hvu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  by_contra he
  have hc : ({x,y} : Finset _) ∈ powersetCard 2 T :=
    mem_powersetCard.mpr ⟨insert_subset hx (singleton_subset_iff.mpr hy),
      card_pair (ne_of_apply_ne f he)⟩
  have hb : respects ({{x,y}} : Host n) (near J D) f := by
    simpa [respects] using near_pair he hvu
  obtain ⟨i,hi,hf⟩ := blocked (z:=z₀) hb
  exact h i (mem_biUnion.mpr ⟨_,hc,hi⟩) hf

theorem pair_price (hm : 0 < m) (Δ : ℕ) :
    (m:ℝ) * tariff m Δ 1 2 = (scale Δ)^2 := by
  have : (m:ℝ) ≠ 0 := by positivity
  unfold tariff
  field_simp

end
end Flagship.Containers.Routing.Universality.Pivot
