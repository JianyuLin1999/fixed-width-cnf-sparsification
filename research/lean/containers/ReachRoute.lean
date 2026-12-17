import ReachCube
import RoutingTail

/-!
# Passing the local hypothesis down the binary routing tree
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

namespace Sprinkle
variable {f g₀ : Finset V → ℝ} {L K M : ℕ}


namespace Reach


theorem near_residual (hn : Near H L) : Near (residual H S W) L := by
  refine hn.down fun F hf => ?_
  obtain ⟨E,he,rfl⟩ := mem_image.mp hf
  exact ⟨E,(mem_filter.mp he).1,sdiff_subset⟩

theorem initial (ht : 0 ≤ t) (H : Graph V) (W : Finset V) :
    sectionMass (odds t) H ∅ W ≤ Real.exp (t*W.card) := by
  have h := Z_le ht H W ∅
  simp only [Z,empty_union,law_okay] at h
  rw [sectionMass,mul_comm,Real.exp_nat_mul]
  simpa using (div_le_iff₀ (by positivity)).mp h

theorem route (ht : 0 < t) (hq : 0 ≤ q) (hd : 0 ≤ δ) (hb : β ≤ 1)
    (hn : Near H L)
    (hyp : ∀ (W : Finset V) (A : Graph V), Near A L → ranked A W r →
       loss t A W ≤ β * Real.log (1+t) * W.card → Costs q δ A W) (hr : ∀ E ∈ H, E.card ≤ r)
    (hdj : Disjoint S W) (h : sectionMass t H S W ≤ Real.exp (b-β*S.card)) :
    Routed q δ β b H S W := by
  induction W using Finset.strongInductionOn generalizing S with
  | _ W ih =>
    by_cases hs : Legal H S
    case neg => exact ⟨id,id,fun I hi hi' => False.elim (hs (hi.mono hi'))⟩
    rcases le_or_gt (loss t (residual H S W) W) (β * Real.log (1+t) * W.card) with hl|hl
    · have hb' := Real.one_le_exp_iff.mp ((at_least_one ht.le hs W).trans h)
      exact at_leaf hq hd (sub_nonneg.mp hb') (hyp _ _ (near_residual hn) (residual_ok hs hr) hl)
    obtain ⟨v,hv,hy⟩ := drop ht hb hs hl
    have he := Disjoint.mono_right (erase_subset v W) hdj
    have hvs : v ∉ S := disjoint_right.mp hdj hv
    exact fork hv (ih _ (erase_ssubset hv) (disjoint_insert_left.mpr ⟨notMem_erase _ _, he⟩)
      (yes_budget hb hvs h hy))
      (ih _ (erase_ssubset hv) he ((no_decreases ht.le _ _ _ _).trans h))

end Reach
end Sprinkle

end
end Flagship.Containers.Routing
