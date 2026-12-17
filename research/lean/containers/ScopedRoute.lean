import CoinLaw

/-!
# Routing when only the residuals of the input satisfy the price estimate
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}


def OnSections (H : Graph V) (U : Finset V) (t q β δ : ℝ) : Prop :=
  ∀ (S W : Finset V), S ∪ W ⊆ U → Disjoint S W → Legal H S →
    loss t (residual H S W) W ≤ β * Real.log (1+t) * W.card →
    Costs q δ (residual H S W) W

theorem route_inside (ht : 0 < t) (hq : 0 ≤ q) (hd : 0 ≤ δ) (hb : β ≤ 1)
    (hyp : OnSections H U t q β δ) (hU : S ∪ W ⊆ U)
    (hdj : Disjoint S W) (h : sectionMass t H S W ≤ Real.exp (b-β*S.card)) :
    Routed q δ β b H S W := by
  induction W using Finset.strongInductionOn generalizing S with
  | _ W ih =>
    by_cases hs : Legal H S
    case neg => exact ⟨id,id,fun I hi hi' => False.elim (hs (hi.mono hi'))⟩
    rcases le_or_gt (loss t (residual H S W) W) (β * Real.log (1+t) * W.card) with hl|hl
    · have hb' := Real.one_le_exp_iff.mp ((at_least_one ht.le hs W).trans h)
      exact at_leaf hq hd (sub_nonneg.mp hb') (hyp _ _ hU hdj hs hl)
    obtain ⟨v,hv,hy⟩ := drop ht hb hs hl
    have he := Disjoint.mono_right (erase_subset v W) hdj
    have hvs : v ∉ S := disjoint_right.mp hdj hv
    have h₁ : insert v S ∪ W.erase v ⊆ U := by
      rwa [insert_union,←union_insert,insert_erase hv]
    have h₂ : S ∪ W.erase v ⊆ U := (union_subset_union_right (erase_subset v W)).trans hU
    exact fork hv (ih _ (erase_ssubset hv) h₁ (disjoint_insert_left.mpr ⟨notMem_erase _ _, he⟩)
      (yes_budget hb hvs h hy))
      (ih _ (erase_ssubset hv) h₂ he ((no_decreases ht.le _ _ _ _).trans h))

theorem initial_exact (hu : 0 ≤ u) (H : Graph V) (W : Finset V) :
    sectionMass (odds u) H ∅ W ≤ Real.exp (u*W.card) := by
  have ht : 0 ≤ odds u := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hu)
  calc
    _ ≤ ∑ Y ∈ W.powerset, ∏ _ ∈ Y, odds u := by
      apply sum_le_sum
      intro Y _
      rw [prod_const]
      unfold downWeight
      split <;> first | exact le_rfl | positivity
    _ = (1+odds u)^W.card := by rw [←prod_one_add,prod_const]
    _ = _ := by rw [show 1+odds u = Real.exp u by unfold odds;ring,mul_comm,Real.exp_nat_mul]



end
end Flagship.Containers.Routing
