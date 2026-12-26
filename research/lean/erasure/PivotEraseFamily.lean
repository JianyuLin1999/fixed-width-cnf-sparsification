import KernelBoundary

/-!
# Minimal forbidden sets taken only inside the target edges
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

variable [DecidableEq V]

def inner (W : Finset V) (K H : Graph V) :=
  trim (W.powerset.filter (fun X => X ∉ K ∧ ∃ E ∈ H, X ⊆ E))

structure Frontier (W : Finset V) (K G : Graph V) (k : ℕ) : Prop where
  rank : ranked G W k
  illegal : ∀ E ∈ G, E ∉ K
  face : ∀ E ∈ G, ∀ i ∈ E, E.erase i ∈ K

theorem inner_frontier (hk : IdealOn W K) (hr : ranked H W k) :
    Frontier W K (inner W K H) k := by
  have hu : ∀ X ∈ inner W K H, X ⊆ W ∧ X ∉ K ∧ ∃ E ∈ H, X ⊆ E := by
    intro X hx
    obtain ⟨hw,hX⟩ := mem_filter.mp (trim_subset _ hx)
    exact ⟨mem_powerset.mp hw,hX⟩
  refine ⟨?_,fun X hx => (hu X hx).2.1,?_⟩
  · intro X hx
    obtain ⟨hw,hn,E,he,hx'⟩ := hu X hx
    refine ⟨nonempty_iff_ne_empty.mpr (fun h => hn (h ▸ hk.empty)),hw,
      (card_le_card hx').trans (hr _ he).2.2⟩
  intro X hx i hi
  obtain ⟨hw,hn,E,he,hx'⟩ := hu X hx
  by_contra hg
  have hh := (mem_filter.mp hx).2 (X.erase i) (mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset _ _).trans hw),hg,E,he,(erase_subset _ _).trans hx'⟩)
    (erase_subset _ _)
  exact (erase_ssubset hi).2 hh.ge

theorem inner_cover (hk : IdealOn W K) (hr : ranked H W k) (hh : ∀ X ∈ K, Legal H X) :
    Covers (inner W K H) H := by
  constructor
  · intro E he
    exact trim_cover _ E (mem_filter.mpr
      ⟨mem_powerset.mpr (hr _ he).2.1,fun h => hh E h E he Subset.rfl,E,he,Subset.rfl⟩)
  intro X hx
  exact ⟨(inner_frontier hk hr |>.rank X hx).1,(mem_filter.mp (trim_subset _ hx)).2.2⟩

theorem Frontier.safe (hg : Frontier W K G k) (hk : IdealOn W K) (hx : X ∈ K) :
    Legal G X :=
  fun E he hs => hg.illegal E he (hk.lower hs hx)

end
end Flagship.Containers.Routing.Erasure
