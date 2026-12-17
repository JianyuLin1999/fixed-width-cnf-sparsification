import BarrierTail
import ExpandMaps

/-!
# A simultaneous container theorem with capped stage costs
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}
theorem terminal (hq : 0 < q) (hM : 0 ≤ M) (hm : M ≤ 2^l)
    (hc : 0 ≤ c) (hc' : 4*c ≤ 1) (hn : Sparse K W b c q) (hl : Legal K ∅)
    (hr : ranked H W (2^h)) (hg : Guards K ∅ H)
    (hb : b+c*((stageCost l h:ℝ)*(512*q*W.card)) ≤ M/4) :
    ∃ G, Covers G H ∧ bill q G ≤ M := by
  obtain ⟨r,hr',ht⟩ := priced_plan hm h
  have hy : ranked H W r := fun E he =>
    ⟨(hr E he).1,(hr E he).2.1,(hr E he).2.2.trans hr'⟩
  obtain ⟨G,hg',he⟩ := execute hq le_rfl hc hc' hn hM ht hy hg (empty_subset _) hl
    (by rw [card_empty,Nat.cast_zero];linarith)
  exact ⟨G,hg',he.trans (by linarith [show 0 ≤ (1/2:ℝ)^r*M by positivity])⟩

theorem quiet_cost (hq : 0 < q) (hd : 0 < δ) (hm : δ*q*W.card ≤ 2^l)
    (hh : 1 ≤ h) (hd' : δ ≤ 1)
    (hn : Quiet K W (δ/(2048*stageCost l h*q))) (hl : Legal K ∅)
    (hr : ∀ E ∈ H, E.card ≤ 2^h) (hg : Protects K H W) :
    Costs q δ (induced H W) W := by
  have ht : (1:ℝ) ≤ stageCost l h := by exact_mod_cast hh.trans (count_low l h)
  have hp : (0:ℝ) < stageCost l h := by linarith
  have hs : Sparse K W 0 (δ/(2048*stageCost l h)) q := by
    intro T hw hl'
    refine (mul_le_mul_of_nonneg_left (hn _ hw hl') hq.le).trans_eq ?_
    field_simp;ring
  have hc' : 4*(δ/(2048*stageCost l h)) ≤ 1 := by
    rw [mul_div_assoc',div_le_iff₀ (by positivity)]
    linarith
  have hH : ranked (induced H W) W (2^h) := by
    intro E he
    obtain ⟨he,hew⟩ := mem_filter.mp he
    exact ⟨sdiff_nonempty.mpr ((hg _ (empty_subset _) hl) E he) |>.mono sdiff_subset,
      hew,hr E he⟩
  have hg' : Guards K ∅ (induced H W) := by
    intro X hx E he he'
    obtain ⟨he,hew⟩ := mem_filter.mp he
    exact hg _ hew (hx.mono (he'.trans subset_union_right)) E he Subset.rfl
  exact terminal hq (by positivity) hm (by positivity) hc' hs hl hH hg'
    (by field_simp;ring_nf;exact le_rfl)

def rate (l h : ℕ) : ℝ := 2048*stageCost l h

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
      obtain ⟨hs,hc'⟩ := Expansion.freed (by unfold rate; positivity : 0 ≤ δ/(rate l h*q)) hw hx hc
      refine Expansion.fork hq.le hd.le hw hc' ?_ ?_
      · have h₁ := hg X hw hx
        exact ih (Expansion.after K W X) hs (fun E he => (residual_ok h₁ hr E he).2.2)
          (Expansion.propagate hg hw hs.1) ((mul_le_mul_of_nonneg_left
            (Nat.cast_le.mpr (card_le_card hs.1)) (by positivity : 0 ≤ δ*q)).trans hm)
      · have h₂ := card_lt_card (Expansion.reject_smaller hw hx)
        rw [e] at h₂
        exact iK _ h₂ (K:=insert X K)
          (fun T hT ht => hg T hT (fun E he => ht E (mem_insert_of_mem he))) rfl

theorem maps (hq : 0 < q) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hh : 1 ≤ h) (hr : ∀ E ∈ H, E.card ≤ 2^h) (hm : δ*q*W.card ≤ 2^l) :
    Maps H W q δ (rate l h) := by
  obtain ⟨f,g,hf⟩ := route hq hd hd' hh hr (K:=H) (fun _ _ => id) hm
  have ht : 0 < (stageCost l h:ℝ) := by exact_mod_cast (show 1 ≤ stageCost l h from hh.trans (count_low l h))
  have hz : 0 < rate l h*q := by unfold rate; positivity
  refine ⟨f,g,fun I hi hl => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hf I hi hl
  refine ⟨h₁,h₂,h₃,(le_div_iff₀ hd).mpr ?_,h₅⟩
  have hs : δ/(rate l h*q)*(f I).card ≤ W.card := by
    linarith [Nat.cast_nonneg (α:=ℝ) (g (f I)).card]
  rw [div_mul_eq_mul_div,div_le_iff₀ hz] at hs
  linarith

end
end Flagship.Containers.Routing.RatioBound.Barrier
