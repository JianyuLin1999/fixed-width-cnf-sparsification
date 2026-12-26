import FlexSplit

/-!
# Exact decoding by a weighted decision tree
-/
namespace Flagship.Containers.Routing.WeightedCells
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {ι : Type v}
variable {H : Graph V} {S C T W I J U A B F X : Finset V} {v : V}
variable {w d β a b : V → ℝ} {t x y z : ℝ} {r : ℕ}

def Admits (H : Graph V) (w β : V → ℝ) (t : ℝ) (S W : Finset V) (L : ℝ) : Prop :=
  ∃ f g : Finset V → Finset V, ∀ I, Legal H I → S ⊆ I → I ⊆ S ∪ W →
    S ⊆ f I ∧ f I ⊆ I ∧ I ⊆ g (f I) ∧ g (f I) ⊆ S ∪ W ∧
    (∀ J, Legal H J → f I ⊆ J → J ⊆ g (f I) → f J = f I) ∧
    pay w β t (f I) + base w β t (g (f I) \ f I) ≤ L ∧
    ∀ A ⊆ g (f I) \ f I, base w β t A ≤ log (part w t H (f I) A)

variable {L M : ℝ}

theorem Admits.weaken (ha : Admits H w β t S W L) (he : Legal H S → L ≤ M) :
    Admits H w β t S W M := by
  obtain ⟨f,g,h⟩ := ha
  refine ⟨f,g, fun I hi hs hw => ?_⟩
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h I hi hs hw
  exact ⟨h₀,h₁,h₂,h₃,h₄,h₅.trans (he (hi.mono hs)),h₆⟩

theorem split (hv : v ∈ W) (hd : Disjoint S W)
    (hp : Admits H w β t (insert v S) (W.erase v) L)
    (hn : Admits H w β t S (W.erase v) L) :
    Admits H w β t S W L := by
  obtain ⟨f,g,hp⟩ := hp
  obtain ⟨j,k,hn⟩ := hn
  refine ⟨fun I => if v ∈ I then f I else j I,
    fun T => if v ∈ T then g T else k T, fun I hi hs hw => ?_⟩
  dsimp only
  by_cases h : v ∈ I
  · have hu : insert v S ∪ W.erase v = S ∪ W := by
      rw [insert_union,←union_insert,insert_erase hv]
    obtain ⟨ha,hb,hc,he,hf,hg,hh⟩ := hp I hi (insert_subset h hs) (by rwa [hu])
    have hv' : v ∈ f I := ha (mem_insert_self _ _)
    rw [if_pos h,if_pos hv']
    rw [hu] at he
    refine ⟨(subset_insert _ _).trans ha,hb,hc,he,?_,hg,hh⟩
    intro J hJ hF hC
    rw [if_pos (hF hv')]
    exact hf J hJ hF hC
  · have hu : I ⊆ S ∪ W.erase v :=
      cut.mp (subset_erase.mpr ⟨cut.mpr hw, fun hm => h (mem_sdiff.mp hm).1⟩)
    obtain ⟨ha,hb,hc,he,hf,hg,hh⟩ := hn I hi hs hu
    have hv' : v ∉ j I := fun hm => h (hb hm)
    rw [if_neg h,if_neg hv']
    refine ⟨ha,hb,hc,he.trans (union_subset_union_right (erase_subset _ _)),?_,hg,hh⟩
    intro J hJ hF hC
    have hvJ : v ∉ J := by
      intro h'
      exact notMem_erase v W ((mem_union.mp (he (hC h'))).resolve_left (disjoint_right.mp hd hv))
    rw [if_neg hvJ]
    exact hf J hJ hF hC

end
end Flagship.Containers.Routing.WeightedCells
