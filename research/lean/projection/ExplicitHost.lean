import ExplicitSharp
import GlobalDictionary

/-!
# Fitting the explicit template on any sufficiently large number of names
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

open Flagship.Projected.Slots
open Robust.Design
variable {l : ℕ}

open Robust.Cube


open Typical
variable {β p τ π : ℝ} {t n : ℕ}

theorem host_fee [Fintype V] [Fintype X] [DecidableEq (Finset V)] (f : Fin n ≃ (V ⊕ X))
    {Z : Finset (Finset V)} (h : Uniform k (fun a => a ∈ Z)) (hp : 0 ≤ π)
    (hh : ∀ W, cheap W p → Inaccurate τ π Z W) :
    ∀ W, cheap W p → Inaccurate τ π
      (Typical.solutions (edges n k) (Cube.graph k f (filled X k (fun a => a ∈ Z)))) W := by
  intro W hw
  have he := assignment f (Equiv.refl _) Z h
  refine fiber_recall (D:={W}) he hp ?_ W (mem_singleton_self _)
  intro U hu
  obtain ⟨b,_,hu⟩ := mem_biUnion.mp hu
  obtain ⟨W',hw',rfl⟩ := mem_image.mp hu
  obtain rfl := mem_singleton.mp hw'
  exact hh _ (hw.rename f b)

theorem names_fit (hk : 2 ≤ k) (hw : 5 ≤ w)
    (hn : (k+2)*t*widthUnit k w + k ≤ n) : Fintype.card (Board k t w) + k ≤ n := by
  refine le_trans (Nat.add_le_add_right ?_ _) hn
  rw [Fintype.card_prod,Fintype.card_fin]
  refine (Nat.mul_le_mul_left t (board_shape hk hw).visible).trans ?_
  rw [mul_comm (k+2) t,mul_assoc t (k+2)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

def host (k t w : ℕ) (f : Fin n ≃ (Board k t w ⊕ X)) [Fintype X] :=
  Cube.graph k f (filled X k (fun a => a ∈ board k t w))

set_option maxHeartbeats 50000 in
theorem filled_piece [Fintype X] (f : Fin n ≃ (Board k t w ⊕ X))
    (hk : 2 ≤ k) (hw : 5 ≤ w) (hb : 0 ≤ β)
    (hgap : 512*((k:ℝ)+1) ≤ β*w) :
    ∀ W, cheap W ((1-β)*t*Fintype.card (labels k k w)) →
      Inaccurate (recallFee k t w β) (precisionFee k t w β)
        (Typical.solutions (edges n k) (host k t w f)) W := by
  refine host_fee (Z:=board k t w) f (board_uniform hk) (precision_positive k t w β).le ?_
  rintro W ⟨S,hc,hs⟩
  exact one_piece (S:=S) (W:=W) hk hw hb hgap hc hs

end
end Robust.Explicit
