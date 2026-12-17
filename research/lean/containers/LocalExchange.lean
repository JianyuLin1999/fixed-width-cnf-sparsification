import FixedGap

/-!
# Finite independence axioms with a local incidence condition
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}


variable {C' : Finset V} {P : Finset V → Prop} {f : V → ℕ}
         {ι : Type*} {D : Finset ι} {L : ι → Finset V} {Q : ι → Finset V → Prop}
         {b₀ : ℕ}

/-- Finite matroid axioms on the stated support. No requirements off that support. -/
structure ExchangeOn (P : Finset V → Prop) (C : Finset V) : Prop where
  empty : P ∅
  down : ∀ {X Y}, Y ⊆ X → X ⊆ C → P X → P Y
  grow : ∀ {X Y}, X ⊆ C → Y ⊆ C → P X → P Y → X.card < Y.card →
    ∃ v ∈ Y, v ∉ X ∧ P (insert v X)

def Multiplicity (D : Finset ι) (L : ι → Finset V) (b₀ : ℕ) : Prop :=
  ∀ v, (D.filter fun i => v ∈ L i).card ≤ b₀

structure LocalSystem (H : Graph V) (W : Finset V) (D : Finset ι)
    (L : ι → Finset V) (Q : ι → Finset V → Prop) (b₀ : ℕ) : Prop where
  system : ∀ i ∈ D, ExchangeOn (Q i) (L i)
  load : Multiplicity D L b₀
  iff_legal : ∀ X ⊆ W, Legal H X ↔ ∀ i ∈ D, Q i (X ∩ L i)

theorem ExchangeOn.shrink (h : ExchangeOn P C) (hs : S ⊆ C) (hl : P S) :
    ExchangeOn (fun X => P (S ∪ X)) (C \ S) := by
  refine ⟨by simpa using hl,?_,?_⟩
  · intro X Y hy hx hw
    exact h.down (union_subset_union_right hy) (union_subset hs (hx.trans sdiff_subset)) hw
  · intro X Y hx hy h₁ h₂ hxy
    have hn : (S ∪ X).card < (S ∪ Y).card := by
      have hdx : Disjoint S X :=
        disjoint_left.mpr fun v hv hw => (mem_sdiff.mp (hx hw)).2 hv
      have hdy : Disjoint S Y :=
        disjoint_left.mpr fun v hv hw => (mem_sdiff.mp (hy hw)).2 hv
      rw [card_union_of_disjoint hdx,card_union_of_disjoint hdy]
      omega
    obtain ⟨v,hv,hnv,hu⟩ := h.grow (union_subset hs (hx.trans sdiff_subset))
      (union_subset hs (hy.trans sdiff_subset)) h₁ h₂ hn
    simp only [mem_union,not_or] at hnv
    exact ⟨v,(mem_union.mp hv).resolve_left hnv.1,hnv.2,by simpa only [union_insert] using hu⟩

theorem LocalSystem.sectionAt (h : LocalSystem H U D L Q b₀)
    (h₁ : S ⊆ U) (h₂ : W ⊆ U) (hd : Disjoint S W) (hs : Legal H S) :
    LocalSystem (residual H S W) W D (fun i => L i \ (S ∩ L i))
      (fun i X => Q i ((S ∩ L i) ∪ X)) b₀ := by
  constructor
  · intro i hi
    exact (h.system i hi).shrink inter_subset_right ((h.iff_legal S h₁).mp hs i hi)
  · intro v
    refine le_trans (card_le_card ?_) (h.load v)
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,sdiff_subset (mem_filter.mp hi).2⟩
  · intro X hx
    rw [residual_legal hx,h.iff_legal _ (union_subset h₁ (hx.trans h₂))]
    refine forall_congr' fun i => forall_congr' fun _ => ?_
    have he : X ∩ (L i \ (S ∩ L i)) = X ∩ L i := by
      ext v
      simp only [mem_inter,mem_sdiff]
      exact ⟨fun hh => ⟨hh.1,hh.2.1⟩,
        fun hh => ⟨hh.1,hh.2,fun ht => disjoint_left.mp hd ht.1 (hx hh.1)⟩⟩
    rw [he,union_inter_distrib_right]



end
end Flagship.Containers.Routing
