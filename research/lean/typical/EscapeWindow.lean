import EscapeAnchor

/-!
# Uniform escape bound on every subcritical layer for the clique number
-/
namespace Typical.Escape
open Finset Filter Moments Extensions Blocks Face Signal Induced
open scoped Classical Topology
noncomputable section
variable {n k i j p t b : ℕ} {H D R : Graph n k} {X Y : Point n}
variable {u v δ θ z β γ B : ℝ}

theorem layer_mono (hd : D ⊆ H) (j : ℕ) : layer j D ⊆ layer j H :=
  filter_subset_filter _ (solution_mono hd)

theorem subclique (hy : Y ∈ layer j D) (hx : X ∈ Y.powersetCard i) : X ∈ layer i D := by
  obtain ⟨hh,hc⟩ := mem_powersetCard.mp hx
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(edges_mono hh).trans
    (mem_filter.mp (mem_filter.mp hy).1).2⟩,hc⟩

theorem prefix_witness (hu : 0 ≤ u) (hi : k ≤ i)
    (hy : Y ∈ away D R j (4*u)) :
    2*u*j.choose i ≤ ∑ X ∈ Y.powersetCard i,
      if X ∈ away D R i (2*u) then (1:ℝ) else 0 := by
  obtain ⟨hy,hs⟩ := mem_away.mp hy
  have he := (mem_filter.mp hy).2
  have hh (X) (hx : X ∈ Y.powersetCard i) : 1-2*u-inside R X ≤
      if X ∈ away D R i (2*u) then (1:ℝ) else 0 := by
    split
    · linarith [inside_nonneg R X]
    · next hm =>
      have : ¬ inside R X ≤ 1-2*u := fun h => hm (mem_away.mpr ⟨subclique hy hx,h⟩)
      linarith
  apply le_trans _ (sum_le_sum hh)
  unfold inside at hs ⊢
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,density_sum _ _ hi,card_powersetCard,he]
  linarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (j.choose i) (α:=ℝ))]

theorem away_prefix_count (hk : 0 < k) (hi : k ≤ i) (hd : D ⊆ H) (hu : 0 ≤ u)
    (R : Graph n k) (t : ℕ) :
    (2*u*(i+t).choose i) * (away D R (i+t) (4*u)).card ≤
      ∑ X ∈ away D R i (2*u), ((grows H X t).card:ℝ) := by
  let f := fun X => if X ∈ away D R i (2*u) then (1:ℝ) else 0
  have hs (j) (v : ℝ) : away D R j v ⊆ layer j H :=
    (filter_subset _ _).trans (layer_mono hd _)
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  have he (Y) (hy : Y ∈ away D R (i+t) (4*u)) := prefix_witness hu hi hy
  apply (sum_le_sum he).trans
  have hh := sum_le_sum_of_subset_of_nonneg (f:=fun Y : Point n => ∑ X ∈ Y.powersetCard i, f X)
    (hs (i+t) (4*u)) (fun _ _ _ => sum_nonneg fun _ _ => by unfold f; split <;> norm_num)
  apply hh.trans_eq
  rw [sum_prefix hk]
  simp only [f,mul_ite,mul_one,mul_zero,sum_ite_mem,inter_eq_right.mpr (hs i (2*u))]

theorem away_dilate (hk : 0 < k) (hi : k ≤ i) (hn : 0 < n) (hd : D ⊆ H)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hv : 0 < v) (hl : Light i t (b+1) δ H) (hu : 0 ≤ u)
    {y : ℝ} (hs : ((away D R i (2*u)).card:ℝ) ≤ y * ideal n k 0 i) :
    2*u*(away D R (i+t) (4*u)).card ≤ dilation b δ y v * ideal n k 0 (i+t) := by
  have hf : away D R i (2*u) ⊆ layer i H := (filter_subset _ _).trans (layer_mono hd _)
  have he := prefix_power hn hδ hδ' hv hl hf hs
  rw [ideal_split,mul_left_comm] at he
  have hc := (away_prefix_count hk hi hd hu R t).trans he
  rw [mul_comm (2*u),mul_assoc] at hc
  exact le_of_mul_le_mul_left hc (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))

theorem larger_price (hk : 2 ≤ k) {A A' : ℝ} (hA : A < A') {v : ℝ} (hv : 0 < v) :
    ∀ᶠ n in atTop, price A' (scale k n) ≤ v * price A (scale k n) := by
  filter_upwards [margin hk (sub_pos.mpr hA) (1/v) 0] with n hn
  rw [pow_zero,mul_one] at hn
  rw [← div_le_iff₀ (Moments.price_pos A (scale k n)),price,price,← Real.exp_sub,
    show -(A'*scale k n) - -(A*scale k n) = -((A'-A)*scale k n) by ring,Real.exp_neg]
  exact (inv_le_comm₀ (Real.exp_pos _) hv).mpr (by rw [← one_div]; exact hn)

theorem escape_window (hk : 2 ≤ k) (hb : 0 < β) (hb' : β < 1) (hg : 1 < γ)
    (hg' : γ ≤ 2) (h : divided k β γ < k) (hz : 0 < z) (hu : 0 < u)
    (hB : 0 < B) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ z/2 ∧ WHP k (fun n H => ∀ D ⊆ H,
      ∀ j, cutoff k β n ≤ j → j ≤ cutoff k γ n →
      ((away D (region (tint z) θ D) j (4*u)).card:ℝ) ≤
        price B (scale k n) * ideal n k 0 j) := by
  obtain ⟨p,hp,θ,ht,htz,hr⟩ := short_prefix hk hz hu hb hb' (show 0 < B+2 by positivity)
  obtain ⟨b,η,_,hd⟩ := dilation_window hk (show B+1 < B+2 by linarith)
  have hl := anchor_light hk hb (hb'.trans hg) hg' h p (b+1)
  have hf := larger_price hk (show B < B+1 by linarith) (show 0 < 2*u by positivity)
  have he := (scale_top hk).const_mul_atTop (show 0 < β/2 by positivity)
  refine ⟨θ,ht,htz,?_⟩
  apply WHP.mono (hr.and hl)
  filter_upwards [hd,hf,anchor_lower hk (show 0 < p by omega) (show β/2 < β by linarith),
    he.eventually_ge_atTop (k:ℝ),(scale_top hk).eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)]
    with n hc hf' ha he' hs hn H hH D hD j hj hj'
  have hi : k ≤ anchor k p β n := Nat.cast_le.mp (he'.trans ha)
  have hh := away_dilate (by omega) hi hn hD (variance_pos (by linarith)) (variance_low hs)
    (Real.exp_pos (η*scale k n)) (hH.2 j hj') hu.le (hH.1 D hD)
  rw [Nat.add_sub_of_le ((anchor_le k p β n).trans hj)] at hh
  apply le_of_mul_le_mul_left _ (show 0 < 2*u by positivity)
  rw [← mul_assoc (2*u)]
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (ideal_pos hn _ _ _).le
  exact hc.trans ((div_le_self (price_pos _ _).le (by norm_num)).trans hf')

theorem choose_prefix (hk : 0 < k) (hg : 0 < γ) (h : γ^(k-1) < k) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ divided k β γ < k := by
  have hc : Continuous (fun x : ℝ => divided k x γ) := by unfold divided; fun_prop
  have hh : ∀ᶠ x in 𝓝[>] (0:ℝ), divided k x γ < k :=
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const
      (by rwa [divided_zero hk hg])
  have hp : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  exact (hp.and (((eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono
    nhdsWithin_le_nhds).and hh)).exists

end
end Typical.Escape
