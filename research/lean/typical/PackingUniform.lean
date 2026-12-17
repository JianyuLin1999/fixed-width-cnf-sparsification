import RegionLoad

/-!
# Simultaneous counting in adaptively chosen regions
-/
namespace Typical.Packing
open Finset Face Signal Escape Blocks Filter
open scoped Classical Topology
noncomputable section
variable {n k j m : ℕ} {H R D : Graph n k} {x d T Δ : ℝ}

def budget (n k m : ℕ) := ((faces n k).card+1)*m+n

theorem budget_le (hk : 2 ≤ k) (hn : 1 ≤ n) (m : ℕ) :
    (budget n k m:ℝ) ≤ (((k:ℝ)+1)*m+1)*n^(k-1) := by
  have hf : (faces n k).card+1 ≤ (k+1)*n^(k-1) := by
    rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add (faces_card k hn) (Nat.one_le_pow _ _ hn)
  have h : budget n k m ≤ ((k+1)*m+1)*n^(k-1) := by
    rw [budget,Nat.add_mul ((k+1)*m) 1,one_mul,Nat.mul_right_comm (k+1) m]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hf)
      (Nat.le_self_pow (by omega : k-1 ≠ 0) _)
  exact_mod_cast h

def Uniform (j m : ℕ) (x d T Δ : ℝ) (H : Graph n k) : Prop :=
  ∀ R ∈ regions n k m, (R.card:ℝ) ≤ d*n.choose k →
    ¬Dense (localSets R j x) (edges n k) (j.choose k) T Δ H

theorem uniform_bound (hT : 0 < T) (hd : 0 ≤ Δ)
    (hb : (budget n k m:ℝ)*j.choose k*Δ ≤ T/2)
    (he : ∀ R : Graph n k, (R.card:ℝ) ≤ d*n.choose k →
      load (localSets R j x) (edges n k) ≤ T/4) :
    prob (fails (fun H : Graph n k => Uniform j m x d T Δ H)) ≤ 1/2^n := by
  let P := fun (R H : Graph n k) => (R.card:ℝ) ≤ d*n.choose k →
    ¬Dense (localSets R j x) (edges n k) (j.choose k) T Δ H
  have h (R : Graph n k) (_ : R ∈ regions n k m) :
      prob (fails (P R)) ≤ 1/2^(budget n k m) := by
    by_cases hr : (R.card:ℝ) ≤ d*n.choose k
    · apply packing_probability hT hd hb (he R hr)
      intro H hh
      exact by_contra fun h' => (mem_fails.mp hh) (fun _ => h')
    have heq : fails (P R) = ∅ := by
      ext
      simp [P,hr]
    rw [heq]
    simp [prob]
  apply (all_tests _ _ h).trans
  have hc : ((regions n k m).card:ℝ) ≤ 2^(((faces n k).card+1)*m) := by
    exact_mod_cast regions_card n k m
  apply (mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ) ≤ 1/2^(budget n k m))).trans_eq
  rw [budget,pow_add]
  field_simp

theorem uniform_whp (k m : ℕ) (j : ℕ → ℕ) (x d : ℝ) (T Δ : ℕ → ℝ)
    (h : ∀ᶠ n in atTop, 0 < T n ∧ 0 ≤ Δ n ∧
      (budget n k m:ℝ)*(j n).choose k*Δ n ≤ T n/2 ∧
      ∀ R : Graph n k, (R.card:ℝ) ≤ d*n.choose k →
        load (localSets R (j n) x) (edges n k) ≤ T n/4) :
    WHP k (fun n H => Uniform (j n) m x d (T n) (Δ n) H) := by
  apply WHP.of_exponential (f:=fun n : ℕ => (n:ℝ)*Real.log 2)
    (tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos (by norm_num)))
  filter_upwards [h] with n hn
  rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num),← one_div]
  exact uniform_bound hn.1 hn.2.1 hn.2.2.1 hn.2.2.2

theorem region_count (hj : k ≤ j) (hΔ : 0 ≤ Δ)
    (hh : Uniform j m x d T Δ H) (hd : D ⊆ H)
    (hr : R ∈ regions n k m) (hc : (R.card:ℝ) ≤ d*n.choose k)
    (ha : ((away D R j x).card:ℝ) ≤ T) (hb : ((discarded H j Δ).card:ℝ) ≤ T) :
    ((layer j D).card:ℝ) < 3*T := by
  let A := layer j D \ (away D R j x ∪ discarded H j Δ)
  have hl : A ⊆ layer j H := sdiff_subset.trans (layer_mono hd j)
  have he : (A.card:ℝ) < T := by
    by_contra! h
    apply hh R hr hc
    refine ⟨A,?_,h,fun i hi => (mem_filter.mp (mem_filter.mp (hl hi)).1).2,
      capped hΔ hl ?_,?_⟩
    · intro i hi
      obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
      have ht := (mem_filter.mp hi).2
      refine mem_filter.mpr ⟨mem_sets.mpr ht,?_⟩
      have ht' := inside_total R (show k ≤ i.card by omega)
      by_contra! hh
      exact hi' (mem_union_left _ (mem_away.mpr ⟨hi,by linarith⟩))
    · exact disjoint_left.mpr fun i hi hx => (mem_sdiff.mp hi).2 (mem_union_right _ hx)
    · intro i hi
      rw [edges_card,(mem_filter.mp (hl hi)).2]
  have hs : layer j D ⊆ A ∪ (away D R j x ∪ discarded H j Δ) := by
    intro i hi
    by_cases hx : i ∈ away D R j x ∪ discarded H j Δ
    · exact mem_union_right _ hx
    exact mem_union_left _ (mem_sdiff.mpr ⟨hi,hx⟩)
  have hu := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  have hu' := Nat.cast_le (α:=ℝ) |>.mpr hu
  push_cast at hu'
  linarith

end
end Typical.Packing
