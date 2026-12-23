import DecisionDrop
import RoutingMaps

/-!
# A reversible sequence of questions and the remaining partition sum

For a realised fingerprint T the inputs are exactly the independent sets
between T and its decoded container. The bound keeps the contribution of
every subset of the undecided vertices at the leaf.
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section

namespace Decision
variable {V : Type*} [DecidableEq V] {H : Graph V}
variable {W S I C T : Finset V} {v : V} {t β q δ : ℝ} {r : ℕ}

def charge (t β : ℝ) (T C : Finset V) : ℝ :=
  yes t β * T.card + base t β * (C \ T).card

def Admits (H : Graph V) (t β : ℝ) (S W : Finset V) (b : ℝ) : Prop :=
  ∃ f g : Finset V → Finset V, ∀ I, Legal H I → S ⊆ I → I ⊆ S ∪ W →
    S ⊆ f I ∧ f I ⊆ I ∧ I ⊆ g (f I) ∧ g (f I) ⊆ S ∪ W ∧
    (∀ J, Legal H J → f I ⊆ J → J ⊆ g (f I) → f J = f I) ∧
    charge t β (f I) (g (f I)) ≤ b ∧
    ∀ A ⊆ g (f I) \ f I, base t β * A.card ≤ Real.log (sectionMass t H (f I) A)

variable {b d : ℝ}

theorem Admits.weaken (ha : Admits H t β S W b) (he : Legal H S → b ≤ d) :
    Admits H t β S W d := by
  obtain ⟨f,g,h⟩ := ha
  refine ⟨f,g, fun I hi hs hw => ?_⟩
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h I hi hs hw
  exact ⟨h₀,h₁,h₂,h₃,h₄,h₅.trans (he (hi.mono hs)),h₆⟩

theorem split (hv : v ∈ W) (hd : Disjoint S W)
    (hp : Admits H t β (insert v S) (W.erase v) b)
    (hn : Admits H t β S (W.erase v) b) :
    Admits H t β S W b := by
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

/-- Inside A we pay the true log partition sum or the target. Outside A the
target is charged in full. -/
def localBudget (t β : ℝ) (H : Graph V) (S W A : Finset V) : ℝ :=
  budget t β H S A + base t β * ((W.card:ℝ) - A.card)

theorem minimum (H : Graph V) (S W : Finset V) (t β : ℝ) :
    ∃ A ⊆ W, ∀ B ⊆ W, localBudget t β H S W A ≤ localBudget t β H S W B := by
  obtain ⟨A,ha,hu⟩ := exists_min_image W.powerset (localBudget t β H S W)
    (powerset_nonempty W)
  exact ⟨A,mem_powerset.mp ha,fun B hb => hu B (mem_powerset.mpr hb)⟩

theorem offset {A : Finset V} (hv : v ∈ A) (hw : v ∈ W) :
    ((W.erase v).card:ℝ) - (A.erase v).card = W.card - (A.card:ℝ) := by
  have h₁ := card_erase_add_one hv
  have h₂ := card_erase_add_one hw
  rw [←h₁,←h₂,Nat.cast_add,Nat.cast_add]
  ring

end Decision
end
end Flagship.Containers.Routing
