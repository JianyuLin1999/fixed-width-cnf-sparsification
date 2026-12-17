import Trim

/-!
# From a single fixed decoder to a strong converse
-/
namespace Typical.Trim
open Finset Extensions Moments Packing Signal Induced Filter
open scoped Classical Topology
noncomputable section
variable {n k j M : ℕ} {d z ε δ : ℝ} {H : Graph n k} {D : Dictionary n}

theorem bit_gap {N q e m : ℕ} (hd : d ≤ 1) (he : 0 < ε)
    (hz : 0 < z) (hz' : z ≤ 1/2) (hh : entropy z ≤ ε/4)
    (hq : q = quota d ε N) (ha : e = allowance z N)
    (hb : (m:ℝ) ≤ (2:ℝ)^((d-ε)*N)) :
    (m:ℝ)*possibilities N q e / 2^N ≤ (2:ℝ)^(-(ε/8*N)) := by
  have hv : (d-ε/4)*N ≤ (q:ℝ) := by rw [hq]; exact Nat.le_ceil _
  have hv' : q ≤ N := by
    rw [hq,quota,Nat.ceil_le]
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  have ht : (e:ℝ) ≤ z*N := by rw [ha]; exact Nat.floor_le (by positivity)
  have h₂ : (0:ℝ) < 2 := by norm_num
  rw [possibilities,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_le_iff₀ (by positivity)]
  have hl := volume_entropy hz hz' ht
  apply (mul_le_mul hb (mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ (2:ℝ)^(N-q))) (by positivity) (by positivity)).trans
  rw [← Real.rpow_natCast,← Real.rpow_natCast,Nat.cast_sub hv',← Real.rpow_add h₂,
    ← Real.rpow_add h₂,← Real.rpow_add h₂]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg N),
    mul_nonneg he.le (Nat.cast_nonneg N)]

theorem fixed_gap (hd : d ≤ 1) (he : 0 < ε)
    (hz : 0 < z) (hz' : z ≤ 1/2) (hh : entropy z ≤ ε/4)
    (P : Graph n k → Prop) (R : Graph n k → Graph n k)
    (F : Finset (Point n) → Graph n k)
    (hb : (D.card:ℝ) ≤ (2:ℝ)^((d-ε)*n.choose k))
    (h : ∀ H, P H → represents D M δ (solutions (edges n k) H) →
      ∃ W ∈ D, decodes R (quota d ε (n.choose k)) (allowance z (n.choose k)) (F W) H) :
    prob (successes (edges n k) D M δ) ≤ prob (fails P) + (2:ℝ)^(-(ε/8*n.choose k)) := by
  let q := quota d ε (n.choose k)
  let e := allowance z (n.choose k)
  let I := fun W => (univ : Finset (Graph n k)).filter fun H => decodes R q e (F W) H
  have hs : successes (edges n k) D M δ ⊆ fails P ∪ D.biUnion I := by
    intro H hH
    by_cases hp : P H
    · obtain ⟨W,hw,h'⟩ := h _ hp (mem_filter.mp hH).2
      exact mem_union_right _ (mem_biUnion.mpr ⟨W,hw,mem_filter.mpr ⟨mem_univ _,h'⟩⟩)
    exact mem_union_left _ (mem_fails.mpr hp)
  have hun : prob (successes (edges n k) D M δ) ≤ prob (fails P) + prob (D.biUnion I) := by
    rw [prob,prob,prob,← add_div,← Nat.cast_add]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
      ((card_le_card hs).trans (card_union_le _ _))) (by positivity)
  refine hun.trans (add_le_add le_rfl ?_)
  have hi (W) (_ : W ∈ D) : (I W).card ≤ possibilities (n.choose k) q e := by
    simpa only [edge_count] using decode_count R q e (F W) (I W) (fun _ h => (mem_filter.mp h).2)
  have hu := (card_biUnion_le (s:=D) (t:=I)).trans (sum_le_sum hi)
  rw [sum_const,smul_eq_mul] at hu
  rw [prob,edge_count]
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hu)
    (by positivity : 0 ≤ (2:ℝ)^(n.choose k))) ?_
  rw [Nat.cast_mul]
  exact bit_gap (N:=n.choose k) (q:=q) (e:=e) (m:=D.card) hd he hz hz' hh rfl rfl hb

variable {A γ α : ℝ} {err : ℕ → ℝ} {count : ℕ → ℕ}

def Tiny (k : ℕ) (γ A : ℝ) (err : ℕ → ℝ) : Prop :=
  WHP k fun n H => err n*(solutions (edges n k) H).card ≤
    threshold k A n (sizeAt k γ n)/((n.choose k:ℝ)+1)

theorem tiny_zero (k : ℕ) (γ A : ℝ) : Tiny k γ A (fun _ => 0) := by
  apply WHP.of_exponential (f:=fun n => (n:ℝ)) tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hs : 0 < threshold k A n (sizeAt k γ n) :=
    mul_pos (price_pos _ _) (ideal_pos hn _ _ _)
  have hz : ∀ H : Graph n k, (0:ℝ)*(solutions (edges n k) H).card ≤
      threshold k A n (sizeAt k γ n)/((n.choose k:ℝ)+1) :=
    fun _ => by rw [zero_mul]; positivity
  have hf : fails (fun H : Graph n k => (0:ℝ)*(solutions (edges n k) H).card ≤
      threshold k A n (sizeAt k γ n)/((n.choose k:ℝ)+1)) = ∅ := by
    ext H
    exact iff_of_false (fun h => mem_fails.mp h (hz H)) (notMem_empty _)
  rw [hf]
  simp [prob]
  positivity

theorem cheap_count (hk : 2 ≤ k) (ha : 0 ≤ α) (hA : α < A)
    (rate : Tendsto (fun n : ℕ => Real.log (count n) / scale k n) atTop (𝓝 α)) :
    ∀ᶠ n in atTop, ∀ j, (1+4*(count n:ℝ))*threshold k A n j < ideal n k 0 j/2 := by
  have ht := fee_vanish hk hA rate
  have hp := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((scale_top hk).const_mul_atTop (ha.trans_lt hA))
  filter_upwards [hp.eventually_lt_const (by norm_num : (0:ℝ)<1/4),
    ht.eventually_lt_const (by norm_num : (0:ℝ)<1/16),eventually_gt_atTop (0:ℕ)]
    with n h₁ h₂ hn j
  change price A (scale k n) < 1/4 at h₁
  rw [threshold,← mul_assoc,show ideal n k 0 j/2 = (1/2)*ideal n k 0 j by ring]
  exact mul_lt_mul_of_pos_right (by linarith only [h₁,h₂]) (ideal_pos hn _ _ _)

theorem on_layer (hk : 2 ≤ k) (ha : 0 ≤ α) (hA : α < A)
    (hg : 0 < γ) (hg' : γ ≤ 2) (hgk : γ^(k-1) < k)
    (hd : d ≤ 1) (he : 0 < ε) (hz : 0 < z) (hz' : z ≤ 1/2) (hh : entropy z ≤ ε/4)
    (hread : ReadsLayer k γ A d ε z) (ht : Tiny k γ A err)
    (rate : Tendsto (fun n : ℕ => Real.log (count n) / scale k n) atTop (𝓝 α))
    (D : ∀ n, Dictionary n)
    (hb : ∀ᶠ n : ℕ in atTop, ((D n).card:ℝ) ≤ (2:ℝ)^((d-ε)*n.choose k)) :
    Tendsto (fun n => prob (successes (edges n k) (D n) (count n) (err n))) atTop (𝓝 0) := by
  have hp : 0 < k := by omega
  obtain ⟨R,hr⟩ := hread
  have hs := plentiful_whp hk hg hg' (by rw [divided_zero hp hg]; exact hgk)
  have hu := Tendsto.add (hr.and ((show WHP k _ from ht).and hs)) (gap_tendsto hp he)
  rw [zero_add] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall (fun _ => prob_nonneg _)
  filter_upwards [hb,cheap_count hk ha hA rate,eventually_gt_atTop (0:ℕ)] with n hb' hc hn
  let j := sizeAt k γ n
  apply fixed_gap hd he hz hz' hh _ (R n)
    (shadow k j (threshold k A n j/((n.choose k:ℝ)+1))) hb'
  intro H hH hw
  obtain ⟨W,hW,hsub,hbig⟩ := member (hH.2.2 j (anchor_le _ _ _ _))
    (mul_pos (price_pos _ _) (ideal_pos hn _ _ _)).le (hc j) hH.2.1 hw
  exact ⟨W,hW,hH.1 _ hsub hbig⟩

end
end Typical.Trim
