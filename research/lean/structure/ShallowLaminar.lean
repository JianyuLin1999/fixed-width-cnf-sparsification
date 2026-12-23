import ShallowObstruction

/-!
# Laminar traces give disjoint layers
-/
namespace Flagship.Containers.Routing.Traces
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G : Graph V} {W X C U E F S T Z : Finset V} {v : V}
variable {q p x y t a b c w D δ : ℝ} {m d k n i j : ℕ}


/-- Two traces on the same edge are nested or disjoint. -/
def Laminar (H : Graph V) :=
  ∀ E ∈ H, ∀ F ∈ H, ∀ G ∈ H, ¬ Disjoint (E ∩ F) (E ∩ G) →
    E ∩ F ⊆ E ∩ G ∨ E ∩ G ⊆ E ∩ F

theorem Laminar.sub (hl : Laminar H) (ha : A ⊆ H) : Laminar A :=
  fun E he F hf G hg => hl E (ha he) F (ha hf) G (ha hg)

theorem Laminar.restrict (hl : Laminar H) (U : Finset V)
    (ha : ∀ E ∈ A, ∃ F ∈ H, F \ U = E) : Laminar A := by
  intro E he F hf G hg hm
  obtain ⟨J,hj,rfl⟩ := ha E he
  obtain ⟨K,hk,rfl⟩ := ha F hf
  obtain ⟨L,hl',rfl⟩ := ha G hg
  have hd : ¬Disjoint (J ∩ K) (J ∩ L) := fun h =>
    hm (h.mono (inter_subset_inter sdiff_subset sdiff_subset)
      (inter_subset_inter sdiff_subset sdiff_subset))
  rcases hl J hj K hk L hl' hd with h | h
  · left
    intro v hv
    obtain ⟨ha,hb⟩ := mem_inter.mp hv
    exact mem_inter.mpr ⟨ha,mem_sdiff.mpr ⟨(mem_inter.mp (h (mem_inter.mpr
      ⟨(mem_sdiff.mp ha).1,(mem_sdiff.mp hb).1⟩))).2,(mem_sdiff.mp ha).2⟩⟩
  · right
    intro v hv
    obtain ⟨ha,hb⟩ := mem_inter.mp hv
    exact mem_inter.mpr ⟨ha,mem_sdiff.mpr ⟨(mem_inter.mp (h (mem_inter.mpr
      ⟨(mem_sdiff.mp ha).1,(mem_sdiff.mp hb).1⟩))).2,(mem_sdiff.mp ha).2⟩⟩

theorem Laminar.disjoint (hl : Laminar H) (he : E ∈ H) (hs : C ⊆ E)
    (hf : F ∈ layer H C k) (ht : T ∈ layer H C k) (hne : F ≠ T) :
    Disjoint F T := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hf
  obtain ⟨h₃,h₄⟩ := mem_filter.mp ht
  obtain ⟨_,J,hj,rfl⟩ := mem_view.mp h₁
  obtain ⟨_,K,hk,rfl⟩ := mem_view.mp h₃
  by_contra h
  have hi (A : Finset V) : A ∩ C ⊆ E ∩ A :=
    subset_inter (inter_subset_right.trans hs) inter_subset_left
  rcases hl E he J hj K hk (fun hd => h (hd.mono (hi _) (hi _))) with hx | hx
  · apply hne
    exact eq_of_subset_of_card_le (fun _ h =>
      mem_inter.mpr ⟨(mem_inter.mp (hx (hi _ h))).2,(mem_inter.mp h).2⟩) (h₄.trans h₂.symm).le
  · apply hne.symm
    exact eq_of_subset_of_card_le (fun _ h =>
      mem_inter.mpr ⟨(mem_inter.mp (hx (hi _ h))).2,(mem_inter.mp h).2⟩) (h₂.trans h₄.symm).le

theorem Laminar.level (hl : Laminar H) (he : E ∈ H) (hs : C ⊆ E) (k : ℕ) :
    (layer H C k).card*k ≤ C.card := by
  have hi : (layer H C k).biUnion id ⊆ C := by
    intro v hv
    obtain ⟨T,ht,h⟩ := mem_biUnion.mp hv
    exact inside (mem_filter.mp ht).1 h
  have h := card_le_card hi
  rw [card_biUnion] at h
  swap
  · exact fun _ ha _ hb hn => hl.disjoint he hs ha hb hn
  have hh (F) (hf : F ∈ layer H C k) : (id F).card = k := (mem_filter.mp hf).2
  rw [sum_congr rfl hh,sum_const,smul_eq_mul] at h
  exact h

end
end Flagship.Containers.Routing.Traces
