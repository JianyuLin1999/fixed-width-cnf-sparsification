import DecisionStage

/-!
# A strictly smaller interval if a residual cover fails
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section

namespace Decision
variable {V : Type*} [DecidableEq V] {H : Graph V}
variable {W S I C T : Finset V} {v : V} {t β q δ : ℝ} {r : ℕ}

variable {P : Finset V → Prop} {cost : Finset V → ℝ}
variable {Q R : Finset V → Finset V → Prop}
variable {a b : ℝ}

/-- The potential need only pay the length bound for actual restrictions. -/
def Pays (cost : Finset V → ℝ) (S C : Finset V) (δ a b : ℝ) : Prop :=
  ∀ A ⊆ C \ S, (b-δ)*a * (((C \ S).card:ℝ) - A.card) ≤
    δ*(1+a) * (cost C - cost (S ∪ A))

theorem refine_cell (hp : ∀ I, P I → Legal H I) (hs : S ⊆ C) (hd : 0 < δ) (ha : 0 ≤ a)
    (h : ¬ Ready H q δ S C) (hc : LocalMaps (residual H S (C \ S)) (C \ S) q δ a b)
    (hc' : Pays cost S C δ a b) :
    Partition P cost (fun _ B => B ⊂ C) S C := by
  obtain ⟨f,g,hg⟩ := hc
  refine ⟨fun I => S ∪ f (I \ S),fun T => S ∪ g (T \ S),fun I hi hS hC => ?_⟩
  have hw := sdiff_subset_sdiff hC (Subset.rfl : S ⊆ S)
  have hr : Legal (residual H S (C \ S)) (I \ S) := by
    rw [residual_legal hw,union_sdiff_of_subset hS]
    exact hp _ hi
  obtain ⟨h₁,h₂,h₃,h₄,_,hl,hu⟩ := hg _ hw hr
  have ht := h₁.trans hw
  have he := progress hs hd ha h hu h₃ hl
  dsimp only
  rw [erase_fixed ht]
  refine ⟨subset_union_left,union_subset hS (h₁.trans sdiff_subset),cut.mp h₂,he.1,?_,?_,he⟩
  · intro J hJ hT hA
    have hsj := subset_union_left.trans hT
    have hj := cut.mpr hA
    have hj' : Legal (residual H S (C \ S)) (J \ S) := by
      rw [residual_legal (hj.trans h₃),union_sdiff_of_subset hsj]
      exact hp _ hJ
    have h₀ : f (I \ S) ⊆ J \ S := fun v hv =>
      mem_sdiff.mpr ⟨hT (mem_union_right _ hv),(mem_sdiff.mp (ht hv)).2⟩
    rw [h₄ _ hj' h₀ hj]
  · have he' := le_of_mul_le_mul_left (hl.trans (hc' _ h₃))
      (by positivity : 0 < δ*(1+a))
    have hm : Disjoint S (f (I \ S)) :=
      disjoint_left.mpr fun v hv hv' => (mem_sdiff.mp (ht hv')).2 hv
    rw [card_union_of_disjoint hm,Nat.cast_add]
    linarith only [he']

end Decision
end
end Flagship.Containers.Routing
