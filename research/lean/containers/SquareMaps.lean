import SquareRange
import ReachRoute

/-!
# Simultaneous integral-cover containers in the moderate regime
-/
namespace Flagship.Containers.Routing.Square
open Finset Function Fragments Sprinkle
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S : Finset V}
variable {q p K x y t a s δ b u c z : ℝ} {m k n r i h : ℕ}

variable {β : ℝ}

theorem restrict_route (ht : 0 < t) (hq : 0 ≤ q) (hd : 0 ≤ δ) (hb : β ≤ 1)
    (hyp : ∀ U ⊆ W, ∀ A : Graph V, ranked A U r →
      loss t A U ≤ β * Real.log (1+t) * U.card → Costs q δ A U) (hr : ∀ E ∈ H, E.card ≤ r)
    (hdj : Disjoint S W) (h : sectionMass t H S W ≤ Real.exp (b-β*S.card)) :
    Routed q δ β b H S W := by
  induction W using Finset.strongInductionOn generalizing S with
  | _ W ih =>
    by_cases hs : Legal H S
    case neg => exact ⟨id,id,fun I hi hi' => False.elim (hs (hi.mono hi'))⟩
    rcases le_or_gt (loss t (residual H S W) W) (β * Real.log (1+t) * W.card) with hl|hl
    · have hb' := Real.one_le_exp_iff.mp ((at_least_one ht.le hs W).trans h)
      exact at_leaf hq hd (sub_nonneg.mp hb') (hyp _ Subset.rfl _ (residual_ok hs hr) hl)
    obtain ⟨v,hv,hy⟩ := drop ht hb hs hl
    have he := Disjoint.mono_right (erase_subset v W) hdj
    have hvs : v ∉ S := disjoint_right.mp hdj hv
    exact fork hv (ih _ (erase_ssubset hv) (fun U hU => hyp U (hU.trans (erase_subset v W))) (disjoint_insert_left.mpr ⟨notMem_erase _ _, he⟩)
      (yes_budget hb hvs h hy))
      (ih _ (erase_ssubset hv) (fun U hU => hyp U (hU.trans (erase_subset v W))) he ((no_decreases ht.le _ _ _ _).trans h))

theorem maps (hh : 12 ≤ h) (hr : ∀ E ∈ H, E.card ≤ 2^h*h)
    (hq : 0 < q) (hd : 0 < δ) (hd' : δ ≤ 4)
    (hy : 128*δ*q*W.card ≤ (h:ℝ)) :
    Maps H W q δ (2048*h) := by
  let t : ℝ := 512*h*q
  rcases le_or_gt δ (4*t) with hu|hu
  · exact trivial_maps hq.le hd (by unfold t at hu;linarith) H W
  have hh' : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h by omega)
  have ht : 0 < t := by unfold t;positivity
  have ho : 0 < odds t := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  have hyp : ∀ U ⊆ W, ∀ A : Graph V, ranked A U (2^h*h) →
      loss (odds t) A U ≤ δ/4 * Real.log (1+odds t) * U.card → Costs q δ A U := by
    intro U hU A ha hl
    rw [odds_one,Real.log_exp] at hl
    have hs := mul_le_mul_of_nonneg_left
      (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hU)) (show 0 ≤ 128*δ*q by positivity)
    have hn : D A U t ∅ ≤ (h:ℝ)^2 := by
      rw [start_loss ha.base ht.le]
      apply hl.trans
      unfold t
      linarith [mul_le_mul_of_nonneg_left (hs.trans hy) hh'.le]
    obtain ⟨G,hg,hc⟩ := comparison hh hq (show 512*h*q ≤ t by exact le_rfl) ha hn
    rw [start_loss ha.base ht.le] at hc
    refine ⟨G,hg,le_of_mul_le_mul_left ?_ ht⟩
    change t * bill q G ≤ t * (δ*q*U.card)
    exact hc.trans ((mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 4*q)).trans_eq (by ring))
  obtain ⟨f,g,hf⟩ := restrict_route ho hq.le hd.le (by linarith : δ/4 ≤ 1) hyp hr
    (disjoint_empty_left W) (b := t*W.card) (by simpa using Reach.initial ht.le H W)
  refine ⟨f,g,fun I hi hi' => ?_⟩
  obtain ⟨_,h₁,h₂,h₃,h₄,h₅⟩ := hf I hi' (empty_subset _) (by simpa using hi)
  refine ⟨h₁,h₂,by simpa using h₃,(le_div_iff₀ hd).mpr ?_,h₅⟩
  unfold t at h₄
  linarith

end
end Flagship.Containers.Routing.Square
