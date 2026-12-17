import ExpandDecoder
import RoutingTail

/-!
# Simultaneous integral-cover containers with a squared logarithmic budget
-/
namespace Flagship.Containers.Routing.Expansion
open Finset Function Fragments Sprinkle
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R D : ℝ} {m k n r i h s l j d : ℕ} {v : V}

def rate (l h : ℕ) : ℝ := 2048*steps l h

theorem route (hq : 0 < q) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hh : 1 ≤ h) (hr : ∀ E ∈ H, E.card ≤ 2^h) (hg : Protects K H W)
    (hm : δ*q*W.card ≤ 2^l) :
    Routes K H W q δ (δ/(rate l h*q)) := by
  induction W using Finset.strongInductionOn generalizing K H with
  | _ W ih =>
    induction e : (inputs K W).card using Nat.strong_induction_on generalizing K with
    | h n iK =>
      by_cases hl : Legal K ∅
      case neg => exact ⟨id,id,fun I _ hi => False.elim (hl (hi.mono (empty_subset _)))⟩
      by_cases hq' : Quiet K W (δ/(rate l h*q))
      · have hb := quiet_cost hq hd hm hh hd' hq' hl hr hg
        exact ⟨fun _ => ∅,fun _ => W,fun I hi _ =>
          ⟨empty_subset _,hi,Subset.rfl,by simp,hb⟩⟩
      unfold Quiet at hq'
      push Not at hq'
      obtain ⟨X,hw,hx,hc⟩ := hq'
      obtain ⟨hs,hc'⟩ := freed (by unfold rate; positivity : 0 ≤ δ/(rate l h*q)) hw hx hc
      refine fork hq.le hd.le hw hc' ?_ ?_
      · have h₁ := hg X hw hx
        exact ih (after K W X) hs (fun E he => (residual_ok h₁ hr E he).2.2)
          (propagate hg hw hs.1) ((mul_le_mul_of_nonneg_left
            (Nat.cast_le.mpr (card_le_card hs.1)) (by positivity : 0 ≤ δ*q)).trans hm)
      · have h₂ := card_lt_card (reject_smaller hw hx)
        rw [e] at h₂
        exact iK _ h₂ (K:=insert X K)
          (fun T hT ht => hg T hT (fun E he => ht E (mem_insert_of_mem he))) rfl

theorem maps (hq : 0 < q) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hh : 1 ≤ h) (hr : ∀ E ∈ H, E.card ≤ 2^h) (hm : δ*q*W.card ≤ 2^l) :
    Maps H W q δ (rate l h) := by
  obtain ⟨f,g,hf⟩ := route hq hd hd' hh hr (K:=H) (fun _ _ => id) hm
  have ht : 0 < (steps l h:ℝ) := by exact_mod_cast (show 1 ≤ steps l h from hh.trans (steps_ge l h))
  have hz : 0 < rate l h*q := by unfold rate; positivity
  refine ⟨f,g,fun I hi hl => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hf I hi hl
  refine ⟨h₁,h₂,h₃,(le_div_iff₀ hd).mpr ?_,h₅⟩
  have hs : δ/(rate l h*q)*(f I).card ≤ W.card := by
    linarith [Nat.cast_nonneg (α:=ℝ) (g (f I)).card]
  rw [div_mul_eq_mul_div,div_le_iff₀ hz] at hs
  linarith

end
end Flagship.Containers.Routing.Expansion
