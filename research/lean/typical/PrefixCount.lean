import Window

/-!
# Prefix counting under the uniform layer law

We count all prefixes. A deterministic high-moment bound controls
their possibly very unequal extension counts.
-/
namespace Typical.Moments
open Finset Extensions Blocks Signal
open scoped Classical
noncomputable section
variable {n k i j t b L : ℕ} {H D : Graph n k} {δ u v : ℝ}

theorem split_layer (hk : 0 < k) (H : Graph n k) (i t : ℕ) (X U : Point n) :
    X ∈ layer i H ∧ U ∈ grows H X t ↔
      Disjoint X U ∧ X.card = i ∧ X ∪ U ∈ layer (i+t) H := by
  simpa only [grows_empty hk,empty_union] using grows_split H ∅ i t X U

theorem sum_prefix (hk : 0 < k) (H : Graph n k) (i t : ℕ) (f : Point n → ℝ) :
    ∑ Y ∈ layer (i+t) H, ∑ X ∈ Y.powersetCard i, f X =
      ∑ X ∈ layer i H, ((grows H X t).card:ℝ) * f X := by
  simpa only [sum_const,nsmul_eq_mul] using sum_split (split_layer hk H i t)
    (fun X _ => f X)

theorem prefix_near {X Y : Point n} (hy : Y ∈ nearLayer H D j L)
    (hx : X ∈ Y.powersetCard i) : X ∈ nearLayer H D i L := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hx
  obtain ⟨hy,hm⟩ := mem_nearLayer.mp hy
  have he : edges n k X ⊆ edges n k Y := Induced.edges_mono hs
  exact mem_nearLayer.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
    he.trans (mem_filter.mp (mem_filter.mp hy).1).2⟩,hc⟩,
    (card_le_card (sdiff_subset_sdiff he Subset.rfl)).trans hm⟩

theorem near_prefix_count (hk : 0 < k) (H D : Graph n k) (i t L : ℕ) :
    ((i+t).choose i:ℝ) * (nearLayer H D (i+t) L).card ≤
      ∑ X ∈ nearLayer H D i L, ((grows H X t).card:ℝ) := by
  let f := fun X => if X ∈ nearLayer H D i L then (1:ℝ) else 0
  have hrow (Y) (hy : Y ∈ nearLayer H D (i+t) L) :
      (∑ X ∈ Y.powersetCard i, f X) = ((i+t).choose i:ℝ) := by
    have he (X) (hx : X ∈ Y.powersetCard i) : f X = 1 := if_pos (prefix_near hy hx)
    rw [sum_congr rfl he,sum_const,card_powersetCard,(mem_filter.mp
      (mem_nearLayer.mp hy).1).2,nsmul_eq_mul,mul_one]
  have hm : nearLayer H D (i+t) L ⊆ layer (i+t) H := filter_subset _ _
  have hh := sum_le_sum_of_subset_of_nonneg (f:=fun Y : Point n => ∑ X ∈ Y.powersetCard i, f X)
    hm (fun _ _ _ => sum_nonneg fun _ _ => by unfold f; split <;> norm_num)
  rw [sum_congr rfl hrow,sum_const,nsmul_eq_mul,mul_comm,sum_prefix hk] at hh
  have hu := (show nearLayer H D i L ⊆ layer i H from filter_subset _ _)
  simp only [f,mul_ite,mul_one,mul_zero,sum_ite_mem,inter_eq_right.mpr hu] at hh
  exact hh

theorem ideal_split (n k i t : ℕ) :
    ideal n k 0 i * ideal n k i t = ((i+t).choose i:ℝ) * ideal n k 0 (i+t) := by
  have hf : (((i+t).factorial):ℝ) = ((i+t).choose i:ℝ)*i.factorial*t.factorial := by
    have he := Nat.choose_mul_factorial_mul_factorial (show i ≤ i+t by omega)
    rw [Nat.add_sub_cancel_left] at he
    exact_mod_cast he.symm
  rw [ideal,ideal,ideal,volume_add,Nat.zero_add,hf]
  have hi := fact_pos i
  have ht := fact_pos t
  have hq : (0:ℝ) < (i+t).choose i := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  field_simp

theorem power_cut {I : Type*} {S F : Finset I} (hf : F ⊆ S) (g : I → ℝ)
    (hg : ∀ x, 0 ≤ g x) (hv : 0 < v) (b : ℕ) :
    ∑ x ∈ F, g x ≤ F.card*v + (∑ x ∈ S, g x^(b+1))/v^b := by
  have hh (x) (_hx : x ∈ F) : g x ≤ v + g x^(b+1)/v^b := by
    have hp := hg x
    rcases le_total (g x) v with h | h
    · exact h.trans (le_add_of_nonneg_right (by positivity))
    apply le_trans _ (le_add_of_nonneg_left hv.le)
    rw [le_div_iff₀ (by positivity),pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le h _) hp
  apply (sum_le_sum hh).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_div]
  exact add_le_add_right (div_le_div_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg hf (fun x _ _ => pow_nonneg (hg x) _)) (by positivity)) _

def dilation (b : ℕ) (δ u v : ℝ) := u*v + 2^(b+1)/(δ*v^b)

theorem prefix_power (hn : 0 < n) (hd : 0 < δ) (hd' : δ ≤ 1) (hv : 0 < v)
    (hl : Light i t (b+1) δ H) {F : Finset (Point n)}
    (hf : F ⊆ layer i H) (hs : (F.card:ℝ) ≤ u * ideal n k 0 i) :
    ∑ X ∈ F, ((grows H X t).card:ℝ) ≤
      dilation b δ u v * (ideal n k 0 i * ideal n k i t) := by
  have hm := ideal_pos hn k i t
  have ha := ideal_pos hn k 0 i
  have he : powerSum H i t (b+1) ≤ ideal n k 0 i * (2*ideal n k i t)^(b+1)/δ := by
    rw [le_div_iff₀ hd,mul_comm _ δ]
    apply hl.trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith) hm.le) _) ha.le
  apply (power_cut hf (fun X => ((grows H X t).card:ℝ)) (fun _ => Nat.cast_nonneg _)
    (mul_pos hv hm) b).trans
  apply (add_le_add (mul_le_mul_of_nonneg_right hs (mul_pos hv hm).le)
    (div_le_div_of_nonneg_right he (show 0 ≤ (v*ideal n k i t)^b by positivity))).trans_eq
  rw [dilation,pow_succ _ b,mul_pow,mul_pow,pow_add]
  field_simp

theorem prefix_bound (hk : 0 < k) (hn : 0 < n) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hv : 0 < v) (hl : Light i t (b+1) δ H)
    (hs : ((nearLayer H D i L).card:ℝ) ≤ u * ideal n k 0 i) :
    ((nearLayer H D (i+t) L).card:ℝ) ≤ dilation b δ u v * ideal n k 0 (i+t) := by
  have he := prefix_power hn hd hd' hv hl (filter_subset _ _) hs
  rw [ideal_split,mul_left_comm] at he
  exact le_of_mul_le_mul_left ((near_prefix_count hk H D i t L).trans he)
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))

end
end Typical.Moments
