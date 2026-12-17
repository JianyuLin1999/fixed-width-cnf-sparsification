import BoxStage

/-!
# Restriction, reshaping and pairing of independent finite samples
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype I] [Fintype J]
variable [DecidableEq I] [DecidableEq J]

namespace Law
variable (μ : Law X) (ν : Law Y)

theorem restrict {e : I → J} (he : Injective e) :
    (μ.iid J).Carries (fun x i => x (e i)) (μ.iid I) := by
  by_cases hI : Nonempty I
  · let g := invFun e
    have hg : ∀ i, g (e i) = i := leftInverse_invFun he
    apply carries_prod
    intro f
    have hf := on_set (fun _ : J => μ) (univ.image e) (fun j => f (g j))
    simp_rw [prod_image he.injOn,hg] at hf
    exact hf
  have := not_nonempty_iff.mp hI
  apply carries_prod
  intro f
  simp

theorem shuffled (e : I ≃ J) :
    (μ.iid J).Carries (fun x i => x (e i)) (μ.iid I) := μ.restrict e.injective

theorem reshape {e : I → J → K} [Fintype K] [DecidableEq K]
    (he : Injective (uncurry e)) :
    (μ.iid K).Carries (fun x i j => x (e i j)) ((μ.iid J).iid I) := by
  have hc : ((μ.iid J).iid I).Carries (fun x (z:I × J) => x z.1 z.2) (μ.iid (I × J)) := by
    apply carries_prod
    intro f
    simp only [Fintype.prod_prod_type,iid]
    rw [factors _ (fun i (x:J → X) => ∏ j, f (i,j) (x j))]
    exact prod_congr rfl fun i _ => factors _ (fun j => f (i,j))
  intro f
  have h := μ.restrict he (fun x => f (fun i j => x (i,j)))
  exact h.trans (hc (fun x => f (fun i j => x (i,j)))).symm

theorem zip (f : (I → X × Y) → ℝ) :
    (μ.iid I).E (fun x => (ν.iid I).E fun y => f fun i => (x i,y i)) =
      ((μ.prod ν).iid I).E f := by
  have hc : ((μ.iid I).prod (ν.iid I)).Carries (fun z i => (z.1 i,z.2 i)) ((μ.prod ν).iid I) := by
    apply carries_prod
    intro g
    rw [pair]
    simp only [iid]
    conv_lhs => arg 2;ext x;rw [factors _ (fun i y => g i (x i,y))]
    rw [factors _ (fun i x => ν.E fun y => g i (x,y))]
    exact prod_congr rfl fun i _ => (pair μ ν (g i)).symm
  exact ((μ.iid I).pair (ν.iid I) (fun z => f fun i => (z.1 i,z.2 i))).symm.trans (hc f)

theorem uniform [Nonempty X] (e : X ≃ X) (f : X → ℝ) :
    (flat X).E (fun x => f (e x)) = (flat X).E f := by
  simp [E,flat,←mul_sum,Equiv.sum_comp]

end Law

end
end Typical.Boxes
