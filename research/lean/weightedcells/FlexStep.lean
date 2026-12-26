import FlexCommon

/-!
# Strict progress after any violated local cover constraint
-/
namespace Flagship.Containers.Routing.WeightedCells
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {ι : Type v}
variable {H : Graph V} {S C T W I J U A B F X : Finset V} {v : V}
variable {w d β a b : V → ℝ} {t x y z : ℝ} {r : ℕ}

variable {P : Finset V → Prop}

theorem refine_one (hp : ∀ I, P I → Legal H I)
    (hs : S ⊆ C) (hl : Legal H S)
    (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, β i < 1)
    (h₁ : 1 ≤ r) (hr : ∀ E ∈ H, E.card ≤ r) (ht : Erasure.scale r ≤ t)
    (ha : ∀ i, 0 ≤ a i) (hc : Compatible w β a b t)
    (hn : ¬ Local H w β (Erasure.coefficient (5/12) r t) S C) :
    Partition P (account a b) (fun _ B => B ⊂ C) S C := by
  have hu := mt (hereditary hw ht h₁ hl hr (β:=β) (C:=C)) hn
  push Not at hu
  obtain ⟨A,hA,hlt⟩ := hu
  obtain ⟨f,g,hf⟩ := build (H:=H) hw ((Erasure.scale_pos r).trans_le ht) hb
    disjoint_sdiff_self_right A hA
  rw [union_sdiff_of_subset hs] at hf
  refine ⟨f,g,fun I hi hI hC => ?_⟩
  obtain ⟨h₂,h₃,h₄,h₅,h₆,h₇,_⟩ := hf I (hp I hi) hI hC
  have hm := decrease hc h₂ (h₃.trans h₄) h₅
    (h₇.trans_lt (by unfold localBound; linarith only [hlt]))
  exact ⟨h₂,h₃,h₄,h₅,fun J hj => h₆ J (hp J hj),hm.le,strict_subset ha h₂ h₅ hm⟩

end
end Flagship.Containers.Routing.WeightedCells
