import ListSieve

/-!
# Induction with different density bounds on the two links
-/
namespace Typical.Links
open Finset Extensions Signal Induced Trials Blocks Packing Profile Filter Moments
open scoped Classical Topology
noncomputable section
variable {n i s h m K t j : ℕ} {H R : Graph n 2} {A F : Finset (Point n)} {X B : Point n}
variable {x y z u d a b γ C D T : ℝ}
variable {f : ℝ}
theorem list_step (hg : 1 < γ) (hg' : γ < 2) (hc : 0 < C) (ha : a < C*γ)
    (hb : a-Real.log 2 < b) (hd : 0 < d) (hd' : d < Real.exp (-C*2))
    (hle : d < f)
    (h₁ : ListBounds (i+1) m γ b (4*d)) (h₂ : Bounds (i+2) γ b f) :
    ListBounds i (m+1) γ a d := by
  obtain ⟨y,hy,L,hY⟩ := h₁
  obtain ⟨z,hz,hZ⟩ := h₂
  obtain ⟨u,hu,hU⟩ := link_load hg hg'.le i hc ha hd hd'
  obtain ⟨x,hx,hx'⟩ := exists_between
    (lt_min hu (lt_min (show 0 < y/4 by positivity) (show 0 < z/4 by positivity)))
  have hxu := (lt_min_iff.mp hx').1
  obtain ⟨hxy,hxz⟩ := lt_min_iff.mp (lt_min_iff.mp hx').2
  let α := (f-d)/4^i
  let K := exceptions 2 (ratio 2^2) (α/2)
  have hα : 0 < α := div_pos (by linarith) (by positivity)
  refine ⟨x,hx,K*L,?_⟩
  intro s
  have hp : WHP 2 (fun n H => Uniform (length γ i n) s x (d/4^i)
      (fee i γ a n/2) (fee (i+2) γ b n) H) := by
    apply uniform_whp
    filter_upwards [hU,packing_cost i s hg hg'.le hb,eventually_gt_atTop (0:ℕ)] with n hl hk hn
    refine ⟨half_pos (fee_pos _ _ _ hn),(fee_pos _ _ _ hn).le,hk,?_⟩
    intro R hr
    have hs : localSets R (length γ i n) x ⊆ localSets R (length γ i n) u :=
      fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,le_trans (mem_filter.mp h).2 hxu.le⟩
    apply le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
    apply (hl R hr).trans_eq
    rw [fee]
    ring
  apply WHP.mono (((hY s).and (hZ s)).and (hp.and (smooth_whp hα)))
  filter_upwards [length_bounds hg hg'.le i,exceptions_cost i K hg hg'.le hb,
    eventually_gt_atTop (0:ℕ)] with n ht hcst hn H hH X hX R hr hdR
  obtain ⟨B,hB,hb'⟩ := hH.2.2 R
  have hpaid := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB)
    (fee_pos (i+1) γ b hn).le).trans hcst
  apply list_sieve hr hdR hH.2.1 hB hpaid _ _ (fee_pos _ _ _ hn).le
  · intro v _
    apply lift_bound ht.1 hx.le
      (show 4*x ≤ y by linarith) hX (fee_pos _ _ _ hn).le v
    intro Z hZ'
    rw [show length γ i n - 1 = length γ (i+1) n from Nat.sub_sub _ _ _]
    exact hH.1.1 Z hZ' _ (support_region (le_refl 2) _ hr) (shrink_once le_rfl hdR _)
  intro E he hEB
  apply through_bound ht.1 (le_refl 2) (mem_sets.mp he) hx.le
    (show 4*x ≤ z by linarith) hX (fee_pos _ _ _ hn).le
  intro Z hZ'
  rw [show length γ i n - 2 = length γ (i+2) n from Nat.sub_sub _ _ _]
  exact hH.1.2 Z hZ' _ (support_region (le_refl 2) _ hr) (shrink_twice hdR (hb' E he hEB))

end
end Typical.Links
