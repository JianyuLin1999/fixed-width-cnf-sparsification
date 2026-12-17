import HeredityTail

/-!
# Simultaneous maps up to the stretched exponential ceiling
-/
namespace Flagship.Containers.Routing.Sprinkle.Heredity
open Finset Function Fragments Reach Universality.Pivot
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S E F U T : Finset V}
variable {q p K x y t a δ b u c z M R : ℝ} {m k n r i h s l j d : ℕ}

theorem maps (hl : 16 ≤ l) (hr : ∀ E ∈ H, E.card ≤ height l)
    (hq : 0 < q) (hd : 0 < δ) (hd' : δ ≤ 4)
    (hy : 2*threshold l*δ*q*W.card ≤ 2^l) :
    Maps H W q δ (4*threshold l) := by
  let t : ℝ := threshold l*q
  rcases le_or_gt δ (4*t) with hu|hu
  · exact trivial_maps hq.le hd (by unfold t at hu;linarith) H W
  have hh' := positive hl
  have ht : 0 < t := by unfold t;positivity
  have ho : 0 < odds t := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  have hyp : ∀ U ⊆ W, ∀ A : Graph V, ranked A U (height l) →
      loss (odds t) A U ≤ δ/4 * Real.log (1+odds t) * U.card → Costs q δ A U := by
    intro U hU A ha hL
    rw [odds_one,Real.log_exp] at hL
    have hs := mul_le_mul_of_nonneg_left
      (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hU)) (show 0 ≤ 2*threshold l*δ*q by positivity)
    have hn : 8*D A U t ∅ ≤ 2^l := by
      rw [start_loss ha.base ht.le]
      unfold t at hL
      linarith [hs.trans hy]
    obtain ⟨G,hg,hc⟩ := comparison hl hq (show threshold l*q ≤ t by exact le_rfl) (by linarith) ha hn
    rw [start_loss ha.base ht.le] at hc
    refine ⟨G,hg,le_of_mul_le_mul_left ?_ ht⟩
    change t * bill q G ≤ t * (δ*q*U.card)
    exact hc.trans ((mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 4*q)).trans_eq (by ring))
  obtain ⟨f,g,hf⟩ := Square.restrict_route ho hq.le hd.le (by linarith : δ/4 ≤ 1) hyp hr
    (disjoint_empty_left W) (b := t*W.card) (by simpa using Reach.initial ht.le H W)
  refine ⟨f,g,fun I hi hi' => ?_⟩
  obtain ⟨_,h₁,h₂,h₃,h₄,h₅⟩ := hf I hi' (empty_subset _) (by simpa using hi)
  refine ⟨h₁,h₂,by simpa using h₃,(le_div_iff₀ hd).mpr ?_,h₅⟩
  unfold t at h₄
  linarith

end
end Flagship.Containers.Routing.Sprinkle.Heredity
