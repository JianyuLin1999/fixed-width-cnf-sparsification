import SpectrumOffer
import SpectrumFirst

/-!
# A product purchase outside the shared sites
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

theorem transversals (hw : ∀ v, 0 < w v) {f : I → Finset V}
    (hd : ∀ i j, i ≠ j → Disjoint (f i) (f j)) (L : Finset I) :
    ∃ G, Fragments.price w G ≤ ∏ i ∈ L, mass w (f i) ∧
      (L.Nonempty → ∀ F ∈ G, F.Nonempty) ∧
      ∀ E, (∀ i ∈ L, Strike E (f i)) → ∃ F ∈ G, F ⊆ E := by
  induction L using Finset.induction_on with
  | empty => exact ⟨{∅},by simp [Fragments.price],by simp,
      fun E _ => ⟨∅,mem_singleton_self _,empty_subset _⟩⟩
  | @insert i L hi ih =>
    obtain ⟨G,hg,_,hp⟩ := ih
    have h : Offer w (fun E => ∀ j ∈ L, Strike E (f j)) (∏ j ∈ L, mass w (f j)) :=
      ⟨G,hg,hp⟩
    obtain ⟨A,ha,hn,hh⟩ := h.factor hw (Subset.rfl : f i ⊆ f i)
    rw [prod_insert hi]
    refine ⟨A,ha,fun _ => hn,?_⟩
    intro E he
    apply hh E (he _ (mem_insert_self _ _))
    intro j hj
    obtain ⟨v,hv,hv'⟩ := he j (mem_insert_of_mem hj)
    have hji : j ≠ i := fun heq => hi (heq ▸ hj)
    exact ⟨v,mem_sdiff.mpr ⟨hv,disjoint_left.mp (hd j i hji) hv'⟩,hv'⟩

theorem purchase_product [Fintype I] [Nonempty I] (hw : ∀ v, 0 < w v)
    (hc : Costly H w T) {f : I → Finset V} (hf : ∀ i, f i ⊆ W)
    (hh : ∀ i, Hits (singles (f i)) H) :
    T ≤ mass w (twice W f univ) + ∏ i, mass w (f i \ twice W f univ) := by
  let D := twice W f univ
  have hd (i j : I) (hij : i ≠ j) : Disjoint (f i \ D) (f j \ D) := by
    refine disjoint_left.mpr ?_
    intro v hv hv'
    obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
    exact hn (twice_of (hf _ hv) (mem_univ _) (mem_univ _) hij hv (mem_sdiff.mp hv').1)
  obtain ⟨G,hg,hn,hp⟩ := transversals hw hd univ
  have h₁ : Hits (singles D ∪ G) H := by
    refine ⟨?_,fun E he => (mem_union.mp he).elim singles_full (hn univ_nonempty E)⟩
    intro E he
    by_cases h : Disjoint E D
    · have h₂ (i) (_ : i ∈ univ) : Strike E (f i \ D) := by
        obtain ⟨v,hv,hv'⟩ := touches.mp (hh i) E he
        exact ⟨v,hv,mem_sdiff.mpr ⟨hv',disjoint_left.mp h hv⟩⟩
      obtain ⟨F,hF,hF'⟩ := hp E h₂
      exact ⟨F,mem_union_right _ hF,hF'⟩
    obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp h
    exact ⟨{v},mem_union_left _ (mem_image_of_mem _ hv'),singleton_subset_iff.mpr hv⟩
  exact ((hc _ h₁).trans (union_bill hw _ _)).trans (add_le_add (sites_price D w).le hg)

end
end Flagship.Containers.Routing.Precision.Spectrum
