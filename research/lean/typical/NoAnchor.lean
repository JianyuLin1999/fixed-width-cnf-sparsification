import RestrictedSieve

/-!
# The price of a piece without a high-load vertex

This is the one-step sieve with a separate assumption on each singleton
actually used by the family. The assumption is needed only on its support.
-/
namespace Typical.Links
open Finset Extensions Signal Induced Trials Blocks Packing Profile Filter Moments
open scoped Classical Topology
noncomputable section
variable {n s : ℕ} {H R : Graph n 2} {x y z d a b γ C : ℝ}

def NoAnchor (s : ℕ) (γ a d z x : ℝ) (n : ℕ) (H : Graph n 2) : Prop :=
  ∀ R ∈ Face.regions n 2 s, (R.card:ℝ) ≤ d*n.choose 2 →
    ∀ A ⊆ family H ∅ R (sizeAt 2 γ n) x,
    (∀ Y ∈ A, ∀ v ∈ Y, ((R ∩ pairRow H {v}).card:ℝ) ≤ z/4*n.choose 2) →
    (A.card:ℝ) ≤ Links.fee 0 γ a n

theorem empty_layer (H : Graph n 2) : (∅ : Point n) ∈ layer 0 H := by
  rw [← grows_empty (by decide : 0 < 2),grows_zero]
  simp

theorem no_anchor (hg : 1 < γ) (hg' : γ < 2) (ha : 0 < a)
    (hb : a-Real.log 2 < b) (hb' : b < Real.log 2)
    (hd : 0 < d) (hd' : d < coefficient 0 a γ)
    (hz : d < z) (hz' : z < coefficient 0 b γ) :
    ∃ x : ℝ, 0 < x ∧ ∀ s : ℕ, WHP 2 (NoAnchor s γ a d z x) := by
  have hb₀ : b < ((0+1:ℕ):ℝ)*Real.log 2 := by simpa
  obtain ⟨C,hc,ha',hd''⟩ := charge_pay 0 hg ha.le hd'
  obtain ⟨y,hy,hY⟩ := link_bound hg hg' 1 hb₀ (hd.trans hz) hz'
  obtain ⟨w,hw,hW⟩ := link_bound hg hg' 2 hb₀ (hd.trans hz) hz'
  obtain ⟨u,hu,hU⟩ := link_load hg hg'.le 0 hc ha' hd hd''
  obtain ⟨x,hx,hx'⟩ := exists_between
    (lt_min hu (lt_min (show 0 < y/4 by positivity) (show 0 < w/4 by positivity)))
  have hxu := (lt_min_iff.mp hx').1
  obtain ⟨hxy,hxw⟩ := lt_min_iff.mp (lt_min_iff.mp hx').2
  let K := exceptions 2 (ratio 2^2) ((z-d)/2)
  refine ⟨x,hx,?_⟩
  intro s
  have hp : WHP 2 (fun n H => Uniform (length γ 0 n) s x d
      (fee 0 γ a n/2) (fee 2 γ b n) H) := by
    apply uniform_whp
    filter_upwards [hU,packing_cost 0 s hg hg'.le hb,eventually_gt_atTop (0:ℕ)] with n hl hk hn
    refine ⟨half_pos (fee_pos _ _ _ hn),(fee_pos _ _ _ hn).le,hk,?_⟩
    intro R hr
    have hs : localSets R (length γ 0 n) x ⊆ localSets R (length γ 0 n) u :=
      fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,le_trans (mem_filter.mp h).2 hxu.le⟩
    apply le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
    apply (hl R (by simpa using hr)).trans_eq
    rw [fee]
    ring
  apply WHP.mono (((hY s).and (hW s)).and (hp.and (smooth_whp (sub_pos.mpr hz))))
  filter_upwards [length_bounds hg hg'.le 0,exceptions_cost 0 K hg hg'.le hb,
    eventually_gt_atTop (0:ℕ)] with n ht hcst hn H hH R hr hdR A hA hV
  obtain ⟨B,hB,hb₁⟩ := hH.2.2 R
  have hpaid := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB)
    (fee_pos 1 γ b hn).le).trans hcst
  change A ⊆ family H ∅ R (length γ 0 n) x at hA
  apply sieve_subset hA hr hdR hH.2.1 hpaid _ _ (fee_pos _ _ _ hn).le
  · intro v _
    by_cases hh : (through A {v}).Nonempty
    · obtain ⟨Y,hY⟩ := hh
      obtain ⟨hy',hv⟩ := mem_filter.mp hY
      have hu' := hV Y hy' v (singleton_subset_iff.mp hv)
      apply le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hA)))
      apply through_bound ht.1 (by decide : 1 ≤ 2) (card_singleton _) hx.le
        (show 4*x ≤ y by linarith) (empty_layer H) (fee_pos _ _ _ hn).le
      intro Z hZ'
      exact hH.1.1 Z hZ' _ (support_region (le_refl 2) _ hr) (by simpa using hu')
    rw [not_nonempty_iff_eq_empty.mp hh,card_empty,Nat.cast_zero]
    exact (fee_pos _ _ _ hn).le
  intro E he hEB
  apply le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hA)))
  apply through_bound ht.1 (le_refl 2) (mem_sets.mp he) hx.le
    (show 4*x ≤ w by linarith) (empty_layer H) (fee_pos _ _ _ hn).le
  intro Z hZ'
  apply hH.1.2 Z hZ' _ (support_region (le_refl 2) _ hr)
  exact shrink_twice (d:=d) (i:=0) (by simpa using hdR) (by simpa using hb₁ E he hEB)

end
end Typical.Links
