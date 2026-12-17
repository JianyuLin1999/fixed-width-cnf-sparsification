import EscapeWindow
import Packing

/-!
# Deleting cliques supported by a high-degree edge

We need a bound on total discarded mass only. A single averaged moment
over all k-set prefixes suffices, even when the required threshold is
well below the largest extension count.
-/
namespace Typical.Packing
open Finset Moments Extensions
open scoped Classical
noncomputable section
variable {n k j t b : ℕ} {H : Graph n k} {Δ δ : ℝ} {X : Point n}

def deg (H : Graph n k) (j : ℕ) (X : Point n) :=
  ((layer j H).filter fun Y => X ⊆ Y).card

theorem deg_le (H : Graph n k) {i : ℕ} (hx : X.card = i) (t : ℕ) :
    deg H (i+t) X ≤ (grows H X t).card := by
  apply card_le_card_of_injOn (fun Y => Y \ X)
  · intro Y hy
    obtain ⟨hy,hs⟩ := mem_filter.mp hy
    apply mem_grows.mpr
    rw [card_sdiff_of_subset hs,(mem_filter.mp hy).2,hx,Nat.add_sub_cancel_left]
    exact ⟨rfl,disjoint_sdiff,by
      rw [fresh,union_sdiff_of_subset hs]
      exact sdiff_subset.trans (mem_filter.mp (mem_filter.mp hy).1).2⟩
  · intro Y hy Z hz h
    have hs : X ⊆ Y := (mem_filter.mp hy).2
    have ht : X ⊆ Z := (mem_filter.mp hz).2
    change Y \ X = Z \ X at h
    rw [← union_sdiff_of_subset hs,← union_sdiff_of_subset ht,h]

def hot (H : Graph n k) (j : ℕ) (Δ : ℝ) :=
  (layer k H).filter fun X => Δ < (deg H j X:ℝ)

def discarded (H : Graph n k) (j : ℕ) (Δ : ℝ) :=
  (hot H j Δ).biUnion fun X => (layer j H).filter fun Y => X ⊆ Y

theorem discarded_bound (H : Graph n k) (hΔ : 0 < Δ) (t b : ℕ) :
    ((discarded H (k+t) Δ).card:ℝ) * Δ^b ≤ powerSum H k t (b+1) := by
  let A := hot H (k+t) Δ
  have he : ((discarded H (k+t) Δ).card:ℝ) ≤
      ∑ X ∈ A, (deg H (k+t) X:ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr card_biUnion_le
  have hh (X) (hx : X ∈ A) :
      (deg H (k+t) X:ℝ)*Δ^b ≤ ((grows H X t).card:ℝ)^(b+1) := by
    obtain ⟨hl,hd⟩ := mem_filter.mp hx
    have hg : (deg H (k+t) X:ℝ) ≤ (grows H X t).card :=
      Nat.cast_le.mpr (deg_le H (mem_filter.mp hl).2 t)
    rw [pow_succ']
    exact mul_le_mul hg (pow_le_pow_left₀ hΔ.le (hd.le.trans hg) _) (by positivity) (by positivity)
  apply (mul_le_mul_of_nonneg_right he (pow_nonneg hΔ.le b)).trans
  rw [sum_mul]
  exact (sum_le_sum hh).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => by positivity))

theorem discarded_light (hn : 0 < n) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hl : Light k t (b+1) δ H) {v : ℝ} (hv : 0 < v) :
    ((discarded H (k+t) (v*ideal n k k t)).card:ℝ) ≤
      (2^(b+1)/(δ*v^b))*((k+t).choose k:ℝ)*ideal n k 0 (k+t) := by
  have hm := ideal_pos hn k k t
  have ha := ideal_pos hn k 0 k
  have hd := discarded_bound H (mul_pos hv hm) t b
  have hh := (mul_le_mul_of_nonneg_left hd hδ.le).trans hl
  have he : ((1+δ)*ideal n k k t)^(b+1) ≤ (2*ideal n k k t)^(b+1) :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (by linarith) hm.le) _
  have hx := hh.trans (mul_le_mul_of_nonneg_left he ha.le)
  rw [mul_assoc,← ideal_split]
  apply le_of_mul_le_mul_left _ hδ
  apply le_of_mul_le_mul_right _ (show 0 < (v*ideal n k k t)^b by positivity)
  rw [mul_assoc δ]
  apply hx.trans_eq
  rw [mul_pow,mul_pow,pow_succ _ b,pow_succ _ b]
  field_simp

theorem capped {A : Finset (Point n)} (hΔ : 0 ≤ Δ) (ha : A ⊆ layer j H)
    (hd : Disjoint A (discarded H j Δ)) : Cap A (edges n k) Δ := by
  intro e
  by_cases hu : (A.filter (fun X => e ∈ edges n k X)).Nonempty
  · obtain ⟨X,hX⟩ := hu
    obtain ⟨hX,he⟩ := mem_filter.mp hX
    have hh := ha hX
    have hi := (mem_filter.mp he).2
    have hs : e.val ∈ layer k H := Escape.subclique hh
      (mem_powersetCard.mpr ⟨hi,(mem_powersetCard.mp e.property).2⟩)
    have hle : (deg H j e.val:ℝ) ≤ Δ := by
      by_contra! h
      exact disjoint_left.mp hd hX (mem_biUnion.mpr
        ⟨e.val,mem_filter.mpr ⟨hs,h⟩,mem_filter.mpr ⟨hh,hi⟩⟩)
    apply le_trans _ hle
    apply Nat.cast_le.mpr
    apply card_le_card
    intro Y hy
    obtain ⟨hm,hf⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨ha hm,(mem_filter.mp hf).2⟩
  rw [not_nonempty_iff_eq_empty.mp hu,card_empty,Nat.cast_zero]
  exact hΔ

end
end Typical.Packing
