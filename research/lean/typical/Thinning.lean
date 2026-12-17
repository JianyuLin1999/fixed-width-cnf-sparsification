import AnchorEnergy

/-!
# Only actual cliques are charged as anchors

The variance calculation is uniform over deterministic choices of the
candidate list. There is no union bound over lists chosen from the host.
-/
namespace Typical.Buckets
open Finset Extensions Signal Induced Links Filter Blocks Profile Tables Moments
open scoped Classical Topology
noncomputable section
variable {n q m t j Q : ℕ} {H : Graph n 2} {ε : ℝ}

theorem prescribed (m : ℕ) (A : ∀ n, Finset (Point n)) (hA : ∀ n, A n ⊆ sets n (m+1))
    (he : 0 < ε) :
    WHP 2 fun n H => norm m n (A n ∩ layer (m+1) H).card ≤
      density (m+1)*norm m n (A n).card + ε := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (scale_top (le_refl 2)).inv_tendsto_atTop
  · exact Eventually.of_forall fun _ => prob_nonneg _
  filter_upwards [eventually_gt_atTop (0:ℕ),(scale_top (le_refl 2)).eventually_gt_atTop 0,
    poly_small (le_refl 2) (↑(m+1:ℕ)/ε^2) (2*m+1)] with n hn hr hp
  exact sample_bound (hA n) hn hr he hp

def thinned (m : ℕ) := density (m+1)*constant m

def chosen (q m : ℕ) (H : Graph n 2) := listAnchors n (m+1) q ∩ layer (m+1) H

theorem chosen_whp (hm : 1 ≤ m) (he : 0 < ε) :
    WHP 2 fun n H => norm m n (chosen (groups m n) m H).card ≤ thinned m + ε := by
  let A := fun n => listAnchors n (m+1) (groups m n)
  have hA (n) : A n ⊆ sets n (m+1) := by
    intro X hx
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hx
    exact mem_sets.mpr (mem_powersetCard.mp h).2
  have hp := density_pos (m+1)
  have hz : 0 < ε/2 := by positivity
  apply (prescribed m A hA hz).mono
  filter_upwards [count_eventually hm (div_pos hz hp),
    (scale_top (le_refl 2)).eventually_gt_atTop 0] with n hh hr H hH
  have hu : norm m n (A n).card ≤ constant m + ε/2/density (m+1) := by
    apply le_trans _ hh
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (num_anchors _ _ _)) (by positivity))
      (by positivity)
  apply hH.trans
  have hf := mul_le_mul_of_nonneg_left hu hp.le
  rw [mul_add,mul_div_cancel₀ _ hp.ne'] at hf
  unfold thinned
  linarith

theorem long_active (hq : 0 < q) (hw : Width (m+1) t H) (ht : t.choose 2 ≤ Q) :
    Solves H Q (q*m+1) j (chosen q m H).card := by
  let A := chosen q m H
  apply Solves.more _ (Nat.mul_one A.card).le
  apply assemble A (fun X hx => (mem_filter.mp (mem_filter.mp (mem_inter.mp hx).2).1).2)
    (fun X hx => cover_full (hw X (mem_filter.mp (mem_inter.mp hx).2).2) j) ht
  intro Y hy hY _
  obtain ⟨X,hx,h⟩ := pigeonhole hq (show q*m < Y.card from hY)
  have hc : X.card = m+1 := by
    obtain ⟨_,_,he⟩ := mem_biUnion.mp hx
    exact (mem_powersetCard.mp he).2
  have hs : X ∈ layer (m+1) H := mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_univ _,(edges_mono h).trans (mem_filter.mp hy).2⟩,hc⟩
  exact ⟨X,mem_inter.mpr ⟨hx,hs⟩,Or.inl h⟩

end
end Typical.Buckets
