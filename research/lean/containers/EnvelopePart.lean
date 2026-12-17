import EnvelopeMean

/-!
# A maximal retained part and its short list of labels
-/
namespace Flagship.Containers.Routing.Envelope
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R d₀ : ℝ} {m k n r i h s l j d : ℕ} {v : V}

theorem survives (hr : ranked H W k) (hf : F ∈ remain H (low H W X t p s) X)
    (hU : U ⊆ F) (hs : U.card ≤ s) :
    (1/16:ℝ)^U.card * score H W t p X ≤ score H W t p (X ∪ U) := by
  obtain ⟨hm,hl⟩ := mem_filter.mp hf
  have h := hU.trans (active_size hr hm).1
  obtain ⟨E,he,hh⟩ := (lives hm).1
  by_cases hn : U.Nonempty
  · refine le_of_not_gt fun hy => hl U (mem_filter.mpr ⟨mem_powerset.mpr h,hn,hs,?_,hy⟩) hU
    exact ⟨_,he,hU.trans (hh.symm.subset.trans sdiff_subset)⟩
  · rw [not_nonempty_iff_eq_empty.mp hn,union_empty,card_empty,pow_zero,one_mul]

theorem move_debt (hp : 0 < p) (ht : 0 ≤ t) (hx : Legal H X)
    (hk : U.card ≤ k)
    (hv : (1/16:ℝ)^U.card * score H W t p X ≤ score H W t p (X ∪ U)) :
    Legal H (X ∪ U) ∧ debt H W t p (X ∪ U) ≤ debt H W t p X + 4*k := by
  have hz : 0 < score H W t p X := val_pos ht (by positivity) hx W
  have hz' := mul_pos (show 0 < (1/16:ℝ)^U.card by positivity) hz
  constructor
  · by_contra hn
    rw [score,score,val_zero hn] at hv
    exact hz'.not_ge hv
  have h₀ := Real.log_le_log hz' hv
  rw [Real.log_mul (by positivity) hz.ne',Real.log_pow] at h₀
  have h₁ : -(4:ℝ) ≤ Real.log (1/16) := by
    rw [show (1:ℝ)/16 = (2^4)⁻¹ by norm_num,Real.log_inv,Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  change -Real.log (score H W t p (X ∪ U)) ≤ -Real.log (score H W t p X) + 4*k
  linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) U.card),
    Nat.cast_le (α:=ℝ) |>.mpr hk]

theorem maximal (hp : 0 < p) (ht : 0 ≤ t)
    (hr : ranked H W k) (hx : Legal H X)
    (hf : F ∈ remain H (low H W X t p s) X) :
    ∃ U ⊆ F, s ≤ U.card ∧ Legal H (X ∪ U) ∧
      (F \ U).Nonempty ∧ F \ U ⊆ labelsAt H W (X ∪ U) t p ∧
      (1/16:ℝ)^U.card * score H W t p X ≤ score H W t p (X ∪ U) ∧
      debt H W t p (X ∪ U) ≤ debt H W t p X + 4*k := by
  have h := (mem_filter.mp hf).1
  have hn := hazard Subset.rfl h
  have hs : s ≤ F.card := by
    by_contra! hs
    exact hn (move_debt hp ht hx (active_size hr h).2 (survives hr hf Subset.rfl hs.le)).1
  let A := F.powerset.filter fun U =>
    (1/16:ℝ)^U.card * score H W t p X ≤ score H W t p (X ∪ U)
  obtain ⟨B,hb⟩ := powersetCard_nonempty.mpr hs
  obtain ⟨hb',he⟩ := mem_powersetCard.mp hb
  have hb₁ : B ∈ A := mem_filter.mpr ⟨mem_powerset.mpr hb',survives hr hf hb' he.le⟩
  obtain ⟨U,hu,hu'⟩ := exists_max_image A card ⟨B,hb₁⟩
  obtain ⟨hU,hv⟩ := mem_filter.mp hu
  have hus := mem_powerset.mp hU
  obtain ⟨hy,hd⟩ := move_debt hp ht hx ((card_le_card hus).trans (active_size hr h).2) hv
  refine ⟨U,hus,he ▸ hu' B hb₁,hy,sdiff_nonempty.mpr ?_,?_,hv,hd⟩
  · intro h'
    exact hn (by rwa [Subset.antisymm h' hus])
  · intro v hv'
    obtain ⟨hv₁,hv₂⟩ := mem_sdiff.mp hv'
    refine mem_filter.mpr ⟨(active_size hr h).1 hv₁,?_⟩
    have hc : score H W t p (X ∪ insert v U) <
        (1/16:ℝ)^(insert v U).card * score H W t p X := by
      by_contra! he'
      have h₂ := hu' (insert v U) (mem_filter.mpr
        ⟨mem_powerset.mpr (insert_subset hv₁ hus),he'⟩)
      rw [card_insert_of_notMem hv₂] at h₂
      omega
    rw [card_insert_of_notMem hv₂,pow_succ',mul_assoc] at hc
    rw [union_assoc,union_comm U,singleton_union]
    exact hc.le.trans (mul_le_mul_of_nonneg_left hv (by norm_num))

end
end Flagship.Containers.Routing.Envelope
