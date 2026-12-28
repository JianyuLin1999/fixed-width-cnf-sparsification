import JointMass

/-!
# Choosing a question with a minimal positive class
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {A W U X Y S F E D B Z : Finset V} {v₀ u₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

variable {H G : Graph V}
open Dyad Dyad.Exact Dyad.Exact.Edit

variable {D₀ : V → Finset V} {g : I → Finset V}

/-- On shared resources, the positive answers to the two questions are ordered.
The condition is imposed only on pairs that can use the same resource. -/
def orderedTests (U : Finset V) (J : Finset I) (f : I → Finset V)
    (D : V → Finset V) :=
  ∀ v ∈ U, ∀ u ∈ U, ¬Disjoint (D v) (D u) →
    (∀ j ∈ J, v ∈ f j → u ∈ f j) ∨ (∀ j ∈ J, u ∈ f j → v ∈ f j)

def splitsAt (f : I → Finset V) (J : Finset I) (v : V) : Prop :=
  (∃ i ∈ J, v ∈ f i) ∧ ∃ i ∈ J, v ∉ f i

omit [DecidableEq V] in
theorem orderedTests.restrict (he : orderedTests U J f D₀) (hp : P ⊆ J) :
    orderedTests U P f D₀ := by
  intro v hv u hu hd
  exact (he v hv u hu hd).imp (fun h j hj => h j (hp hj)) (fun h j hj => h j (hp hj))

omit [DecidableEq V] in
theorem splitsAt.up (h : splitsAt f P v₀) (hp : P ⊆ J) : splitsAt f J v₀ := by
  obtain ⟨⟨i,hi,hv⟩,j,hj,hn⟩ := h
  exact ⟨⟨i,hp hi,hv⟩,j,hp hj,hn⟩

theorem orderedTests.pivot (he : orderedTests U J f D₀)
    (hs : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∃ v ∈ U, ¬(v ∈ f i ↔ v ∈ f j))
    (hn : 1 < J.card) :
    ∃ v ∈ U, splitsAt f J v ∧ ∀ u ∈ U,
      splitsAt f (J.filter fun i => v ∈ f i) u → Disjoint (D₀ v) (D₀ u) := by
  let K := U.filter (splitsAt f J)
  let Z := fun v => J.filter fun i => v ∈ f i
  have hk : K.Nonempty := by
    obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp hn
    obtain ⟨v,hv,h⟩ := hs i hi j hj hne
    refine ⟨v,mem_filter.mpr ⟨hv,?_⟩⟩
    by_cases ht : v ∈ f i
    · exact ⟨⟨i,hi,ht⟩,j,hj,fun hu => h (iff_of_true ht hu)⟩
    exact ⟨⟨j,hj,by_contra fun hu => h (iff_of_false ht hu)⟩,i,hi,ht⟩
  obtain ⟨v,hv,hl⟩ := exists_min_image K (fun v => (Z v).card) hk
  refine ⟨v,(mem_filter.mp hv).1,(mem_filter.mp hv).2,?_⟩
  intro u hu hg
  by_contra hd
  have hu' : u ∈ K := mem_filter.mpr ⟨hu,hg.up (filter_subset _ _)⟩
  obtain ⟨j,hj,hju⟩ := hg.2
  obtain ⟨hj',hjv⟩ := mem_filter.mp hj
  rcases he _ (mem_filter.mp hv).1 u hu hd with h|h
  · exact hju (h j hj' hjv)
  have ha : Z u ⊆ Z v := by
    intro k hku
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hku
    exact mem_filter.mpr ⟨h₁,h k h₁ h₂⟩
  have hb := eq_of_subset_of_card_le ha (hl u hu')
  exact hju (mem_filter.mp (show j ∈ Z u from hb.symm ▸ (show j ∈ Z v from hj))).2

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
