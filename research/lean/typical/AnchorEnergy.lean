import AnchorVariance

/-!
# Counting usable anchors after sampling the graph
-/
namespace Typical.Buckets
open Finset Extensions Signal Induced Links Filter Blocks Profile Tables Moments
open scoped Classical Topology
noncomputable section
variable {n m : ℕ} {A : Finset (Point n)} {ε : ℝ}

def discrepancy (m : ℕ) (A : Finset (Point n)) (H : Graph n 2) :=
  ((A ∩ layer m H).card:ℝ) - A.card*density m

theorem discrepancy_eq (hA : A ⊆ sets n m) (H : Graph n 2) :
    discrepancy m A H = ∑ X ∈ A, dev m H X := by
  have hh : A ∩ layer m H = A.filter (fun X => edges n 2 X ⊆ H) := by
    ext X
    simp only [mem_inter,layer,solutions,mem_filter,mem_univ,true_and]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,mem_sets.mp (hA h.1)⟩⟩
  simp only [discrepancy,hh,dev,hit,sum_sub_distrib,sum_const,nsmul_eq_mul,
    ← sum_filter,mul_one]

theorem energy (hA : A ⊆ sets n (m+1)) :
    ∑ H : Graph n 2, discrepancy (m+1) A H ^ 2 ≤
      space n 2*((n:ℝ)^(m+1)*↑(m+1:ℕ)*n^m) := by
  have hs := space_pos n 2
  have hX (X) (hx : X ∈ A) :
      ∑ H : Graph n 2, ∑ Y ∈ A, dev (m+1) H X * dev (m+1) H Y ≤
        ((m:ℝ)+1)*n^m*space n 2 := by
    rw [sum_comm]
    apply (sum_le_sum (fun Y hy => cov (mem_sets.mp (hA hx)) (mem_sets.mp (hA hy)))).trans
    have hif (Y) : (if Disjoint X Y then 0 else space n 2) =
        (if ¬Disjoint X Y then space n 2 else 0) := by split <;> simp_all
    simp_rw [hif]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast touches hA hx) hs.le
  have hc : (A.card:ℝ) ≤ (n:ℝ)^(m+1) := by
    exact_mod_cast (card_le_card hA).trans
      ((card_sets _ _).le.trans (Nat.choose_le_pow _ _))
  simp_rw [discrepancy_eq hA,sq,sum_mul_sum]
  rw [sum_comm]
  apply (sum_le_sum hX).trans
  rw [sum_const,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)

theorem sample_bound (hA : A ⊆ sets n (m+1)) (hn : 0 < n) (hr : 0 < scale 2 n)
    (he : 0 < ε) (hp : (↑(m+1:ℕ):ℝ)/ε^2 * scale 2 n^(2*m+1) ≤ (n:ℝ)) :
    prob (fails (fun H : Graph n 2 =>
      norm m n (A ∩ layer (m+1) H).card ≤ density (m+1)*norm m n A.card+ε)) ≤
        (scale 2 n)⁻¹ := by
  let D := ε*(n:ℝ)^(m+1) / scale 2 n^m
  have hd : 0 < D := by unfold D; positivity
  let P := fun H : Graph n 2 =>
    norm m n (A ∩ layer (m+1) H).card ≤ density (m+1)*norm m n A.card+ε
  have hh (H) (hH : H ∈ fails P) : D^2 ≤ discrepancy (m+1) A H ^ 2 := by
    have hu : ¬ P H := mem_fails.mp hH
    unfold P norm at hu
    push Not at hu
    rw [← mul_div_assoc,div_add' _ _ _ (by positivity : (n:ℝ)^(m+1) ≠ 0),
      div_lt_div_iff_of_pos_right (by positivity)] at hu
    apply pow_le_pow_left₀ hd.le
    unfold D discrepancy
    rw [div_le_iff₀ (by positivity)]
    linarith only [hu]
  have hv := Trials.markov _ (fun H => discrepancy (m+1) A H ^ 2) (fun _ => sq_nonneg _) hh
  apply le_of_mul_le_mul_right _ (pow_pos hd 2)
  apply hv.trans
  apply (div_le_iff₀ (space_pos n 2)).mpr
  apply (energy hA).trans
  rw [mul_comm _ (space n 2)]
  apply mul_le_mul_of_nonneg_left _ (space_pos _ _).le
  unfold D
  rw [inv_mul_eq_div,le_div_iff₀ hr,div_pow,le_div_iff₀ (by positivity),mul_pow]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),pow_succ,pow_mul] at hp
  apply le_trans _ (show (n:ℝ)^(m+1)*n^m * (↑(m+1:ℕ)*((scale 2 n^2)^m*scale 2 n)) ≤ _
    from (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (n:ℝ)^(m+1)*n^m)).trans_eq (by ring))
  exact le_of_eq (by ring)

end
end Typical.Buckets
