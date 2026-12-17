import TableCover

/-!
# One table per anchor and uniform bounds for all anchors
-/
namespace Typical.Tables
open Finset Extensions Signal Induced Links Filter Blocks
open scoped Classical Topology
noncomputable section
variable {n m Q t M j : ℕ} {X Y : Point n} {H : Graph n 2} {u : ℝ}

def Extendible (m : ℕ) (H : Graph n 2) : Prop :=
  ∀ X : Point n, X.card < m → (nexts H X).Nonempty

def Width (m t : ℕ) (H : Graph n 2) : Prop :=
  ∀ X : Point n, X.card = m → (nexts H X).card ≤ t

theorem complete (hc : Extendible m H) (hy : Y ∈ solutions (edges n 2) H) (hh : Y.card ≤ m) :
    ∃ X ∈ layer m H, Y ⊆ X := by
  suffices hh' : ∀ a : ℕ, Y.card ≤ a → a ≤ m → ∃ X ∈ layer a H, Y ⊆ X from
    hh' _ hh le_rfl
  intro a ha
  induction a,ha using Nat.le_induction with
  | base => exact fun _ => ⟨Y,mem_filter.mpr ⟨hy,rfl⟩,Subset.rfl⟩
  | succ a ha ih =>
    intro hm
    obtain ⟨X,hx,hs⟩ := ih (by omega)
    have hX := (mem_filter.mp hx).2
    obtain ⟨v,hv⟩ := hc X (by omega)
    obtain ⟨hn,hf⟩ := mem_nexts.mp hv
    have hu : ({v} : Point n) ∈ grows H X 1 :=
      mem_grows.mpr ⟨card_singleton _,by simpa using hn,hf⟩
    exact ⟨_,grow_union hx hu,hs.trans subset_union_left⟩

theorem all_anchors (hc : Extendible m H) (ht : t.choose 2 ≤ Q)
    (h : ∀ X ∈ layer m H, Covers (nexts H X) j t M) :
    Solves H Q 0 j ((n.choose m)*M) := by
  have hle : (layer m H).card ≤ n.choose m := by
    rw [← card_masks]
    exact card_le_card fun _ hx => mem_masks.mpr (mem_filter.mp hx).2
  apply Solves.more _ (Nat.mul_le_mul_right _ hle)
  apply assemble (layer m H) (fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).2) h ht
  intro Y hy _ _
  rcases le_total Y.card m with h|h
  · obtain ⟨X,hx,hs⟩ := complete hc hy h
    exact ⟨X,hx,Or.inr hs⟩
  obtain ⟨X,hx⟩ := powersetCard_nonempty.mpr h
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hx
  exact ⟨X,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
    (edges_mono hs).trans (mem_filter.mp hy).2⟩,hc⟩,Or.inl hs⟩

theorem anchor_whp (hu : Links.ratio m < u) :
    WHP 2 (fun n H => Extendible m H ∧ Width m (maskSize u n) H) := by
  have hp := Links.ratio_pos m
  obtain ⟨e,he,he'⟩ := exists_between (lt_min (by norm_num : (0:ℝ) < 1)
    (div_pos (sub_pos.mpr hu) hp))
  obtain ⟨he₁,he₂⟩ := lt_min_iff.mp he'
  apply (common_whp m he).mono
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn H hH
  constructor
  · intro X hx
    have hh := (hH X hx.le).1
    have hv : 0 < (1-e)*(Links.ratio X.card*n) :=
      mul_pos (sub_pos.mpr he₁) (mul_pos (Links.ratio_pos _) (by positivity))
    exact card_pos.mp (Nat.cast_pos.mp (hv.trans_le hh))
  intro X hx
  have hh := (hH X hx.le).2
  rw [hx,← mul_assoc] at hh
  apply Nat.le_floor
  have hsmall : (1+e)*Links.ratio m ≤ u := by linarith [(lt_div_iff₀ hp).mp he₂]
  exact hh.trans (mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg n))

def widthBits (u : ℝ) (n : ℕ) := (maskSize u n).choose 2

theorem width_bound {d ε : ℝ} (he : 0 < ε) (hu : 0 < u) (h : u^2 < d+ε/2) :
    ∀ᶠ n : ℕ in atTop, ((dict n 2 (widthBits u n)).card:ℝ) ≤ (2:ℝ)^((d+ε)*n.choose 2) := by
  apply bits (le_refl 2) _ he
  have hlim := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (sub_pos.mpr h)
  filter_upwards [hlim.eventually_ge_atTop (d+ε/2)] with n hn
  have ht : (maskSize u n:ℝ) ≤ u*n := Nat.floor_le (mul_nonneg hu.le (Nat.cast_nonneg _))
  have hl := pow_le_pow_left₀ (Nat.cast_nonneg _) ht 2
  have hh := mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α:=ℝ) n)
  rw [widthBits]
  linarith only [hl,twice_choose (maskSize u n),Nat.cast_nonneg (α:=ℝ) (maskSize u n),hh,
    congrArg (fun z => (d+ε/2)*z) (twice_choose n)]

end
end Typical.Tables
