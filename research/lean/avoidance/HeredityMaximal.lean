import HeredityGate

/-!
# Choose a maximal admissible part rather than fixing its size
-/
namespace Flagship.Containers.Routing.Sprinkle.Heredity
open Finset Function Fragments Reach Universality.Pivot
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S E F U T : Finset V}
variable {q p K x y t a δ b u c z M R : ℝ} {m k n r i h s l j d : ℕ}


theorem maximal_part (ht : 0 ≤ t) (hj : 4 ≤ j) (hk : 2 ≤ k)
    (hr : ranked H W k) (hx : Legal H X) (hm : k-s = drops k j)
    (hf : F ∈ remain H (rare H W X t (cutoff j) s) X) :
    ∃ U ⊆ F, k ≤ 2*U.card ∧ s ≤ U.card ∧
      cutoff j^U.card * Z H W t X ≤ Z H W t (X ∪ U) ∧ Legal H (X ∪ U) ∧
      (F \ U).Nonempty ∧ F \ U ⊆ gate H W (X ∪ U) t ∧
      D H W t (X ∪ U) ≤ D H W t X + 4*k*j := by
  have h := (mem_filter.mp hf).1
  obtain ⟨hw,hk'⟩ := active_size hr h
  have hc : 0 < cutoff j := by unfold cutoff; positivity
  have hh := large ht hc hr hx hf
  obtain ⟨hm',hn,hn'⟩ := split_size hj hk hm hh hk'
  let A := F.powerset.filter fun U =>
    cutoff j^U.card * Z H W t X ≤ Z H W t (X ∪ U)
  obtain ⟨B,hb⟩ := powersetCard_nonempty.mpr (show s ≤ F.card by omega)
  obtain ⟨hb',he⟩ := mem_powersetCard.mp hb
  have hb₁ : B ∈ A := mem_filter.mpr ⟨mem_powerset.mpr hb',
    survives hr hf (card_pos.mp (by omega)) hb' he.le⟩
  obtain ⟨U,hu,hu'⟩ := exists_max_image A card ⟨B,hb₁⟩
  obtain ⟨hU,hv⟩ := mem_filter.mp hu
  have hs := mem_powerset.mp hU
  have h₁ := hu' B hb₁
  have hy : Legal H (X ∪ U) := by
    by_contra he'
    rw [Z_zero he'] at hv
    exact (mul_pos (pow_pos hc _) (Z_pos ht hx _)).not_ge hv
  refine ⟨U,hs,by omega,by omega,hv,hy,?_,?_,?_⟩
  · by_contra! he'
    apply hazard Subset.rfl h
    rwa [Subset.antisymm (sdiff_eq_empty_iff_subset.mp he') hs]
  · intro v hv'
    obtain ⟨hv₁,hv₂⟩ := mem_sdiff.mp hv'
    have hf' : Z H W t (X ∪ insert v U) < cutoff j^(insert v U).card * Z H W t X := by
      by_contra! h'
      have h₂ := hu' _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hv₁ hs),h'⟩)
      rw [card_insert_of_notMem hv₂] at h₂
      omega
    rw [card_insert_of_notMem hv₂,pow_succ',mul_assoc] at hf'
    have hc' : cutoff j ≤ 1/8 := by
      unfold cutoff
      refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 3 ≤ 4*j by omega)).trans ?_
      norm_num
    refine mem_filter.mpr ⟨hw hv₁,?_⟩
    rw [union_assoc,union_comm U,singleton_union]
    exact hf'.le.trans (mul_le_mul hc' hv
      (mul_nonneg (pow_nonneg hc.le _) (Z_nonneg ht H W X)) (by norm_num))
  · have h₂ := Real.log_le_log (mul_pos (pow_pos hc _) (Z_pos ht hx _)) hv
    rw [Real.log_mul (by positivity) (Z_pos ht hx _).ne',Real.log_pow] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (cutoff_log j) (Nat.cast_nonneg (α:=ℝ) U.card)
    have h₄ := mul_le_mul_of_nonneg_right
      (Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hs).trans hk')) (Nat.cast_nonneg (α:=ℝ) j)
    unfold D
    linarith

end
end Flagship.Containers.Routing.Sprinkle.Heredity
