import RepairUpper

/-!
# A uniform cover bound at large sampling probabilities
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

theorem force_one (hi : i ∈ E) (hs : E ⊆ W) (hq : 0 < q) (ha : 0 ≤ a) :
    Dloss ({E} : Graph V) W (fun _ => q) a ≤ a*q := by
  have hh := sites_rank ({i} : Finset V)
  have he : exp (-(a*q)) ≤ survive ({E} : Graph V) W (fun _ => q) a := by
    have h₁ := extra_sites hh.base (singleton_subset_iff.mpr (hs hi)) (fun _ => q) a
    rw [all_single,sum_singleton] at h₁
    rw [←h₁]
    apply Profile.monotone ha (fun _ _ => hq.le)
    intro X _
    by_cases h : Legal (singles {i}) X
    · have hl : Legal ({E} : Graph V) X := by
        intro F hf hF
        rw [mem_singleton.mp hf] at hF
        exact h _ (mem_image_of_mem (fun x => ({x}:Finset V)) (mem_singleton_self i))
          (singleton_subset_iff.mpr (hF hi))
      simp [okay,h,hl]
    simpa [okay,h] using ok_nn ({E} : Graph V) X
  have hl := log_le_log (exp_pos _) he
  rw [log_exp] at hl
  unfold Dloss
  linarith only [hl]

theorem coarse (hr : ranked H W 2) (hq : 0 < q) (ha : 0 ≤ a)
    (hu : 1/2 ≤ t*q) :
    Dloss H W (fun _ => q) a ≤ a*(1+2*t)*Fragments.price (fun _ => q) H := by
  induction H using Finset.induction_on with
  | empty => simp [Dloss,empty_law,Fragments.price]
  | @insert E G he ih =>
    have hs : G ⊆ insert E G := subset_insert _ _
    have ht' : ({E} : Graph V) ⊆ insert E G := singleton_subset_iff.mpr (mem_insert_self _ _)
    have hl := ih (rank_sub hr hs)
    have hh := union_loss (w:=fun _ : V => q) (fun _ => hq) ha (rank_sub hr ht').base
      (rank_sub hr hs).base
    rw [singleton_union] at hh
    obtain ⟨hn,hb,hk⟩ := hr E (mem_insert_self _ _)
    obtain ⟨i,hi⟩ := hn
    have hx : q ≤ (1+2*t)*q ^ (#E) := by
      have hpos := card_pos.mpr (show E.Nonempty from ⟨i,hi⟩)
      rcases (show #E = 1 ∨ #E = 2 by omega) with h|h
      · rw [h,pow_one]
        nlinarith
      rw [h]
      linarith only [mul_le_mul_of_nonneg_left hu hq.le,sq_nonneg q]
    rw [Fragments.price,sum_insert he,prod_const]
    unfold Fragments.price at hl
    linarith only [hh,hl,force_one hi hb hq ha,mul_le_mul_of_nonneg_left hx ha]

theorem coarse_cover (hr : ranked H W 2) (hq : 0 < q) (ha : 0 ≤ a)
    (hu : 1/2 ≤ t*q) (hg : Covers G H) :
    Dloss H W (fun _ => q) a ≤ a*(1+2*t)*Fragments.price (fun _ => q) G := by
  have hG : ranked G W 2 := by
    intro F hf
    obtain ⟨hn,E,he,hs⟩ := hg.2 F hf
    exact ⟨hn,Subset.trans hs (hr E he).2.1,(card_le_card hs).trans (hr E he).2.2⟩
  apply le_trans _ (coarse hG hq ha hu)
  apply neg_le_neg
  apply log_le_log (Profile.safe hG.base ha (fun _ _ => hq)).1
  apply Profile.monotone ha (fun _ _ => hq.le)
  intro X _
  by_cases h : Legal G X
  · have hh : Legal H X := by
      intro E he hs
      obtain ⟨F,hf,h⟩ := hg.1 E he
      exact ‹Legal G X› _ hf (Subset.trans h hs)
    simp [okay,h,hh]
  simpa [okay,h] using ok_nn H X

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
