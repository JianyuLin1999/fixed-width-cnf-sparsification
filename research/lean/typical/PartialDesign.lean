import SharpThreshold

/-!
# Approximation very close to unit relative error

With sound pieces one may divide a large cover into groups and keep the
best group. The extra allowable factor in the number of pieces is within
a constant of the reciprocal of the required net recall.
-/
namespace Typical.Partial
open Finset Filter Induced Signal
open scoped Classical Topology
noncomputable section
variable {n k M b j t : ℕ} {δ : ℝ}

def groups (δ : ℝ) := ⌊(1-δ/2)/(1-δ)⌋₊

theorem groups_pos (hd : 0 ≤ δ) (hd' : δ < 1) : 0 < groups δ := by
  have hp : 0 < 1-δ := by linarith
  exact Nat.le_floor ((le_div_iff₀ hp).mpr (by push_cast; linarith))

theorem groups_cost (hd' : δ < 1) :
    (groups δ:ℝ)*(1-δ) ≤ 1-δ/2 := by
  have hp : 0 < 1-δ := by linarith
  exact (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg (by linarith) hp.le))

theorem groups_gain (hd : 0 ≤ δ) (hd' : δ < 1) :
    1 ≤ 4*(groups δ:ℝ)*(1-δ) := by
  have hp : 0 < 1-δ := by linarith
  have hh : (1-δ/2)/(1-δ) < (groups δ:ℝ)+1 := Nat.lt_floor_add_one _
  have hg : (1:ℝ) ≤ groups δ := by exact_mod_cast groups_pos hd hd'
  linarith [(div_lt_iff₀ hp).mp hh,mul_le_mul_of_nonneg_right hg hp.le]

theorem best_block {I : Type*} [DecidableEq I] {T : Finset (Finset I)}
    (hb : 0 < b) (hc : T.card ≤ M*b) :
    ∃ A ⊆ T, A.card ≤ M ∧ (T.biUnion id).card ≤ b*(A.biUnion id).card := by
  induction b generalizing T with
  | zero => omega
  | succ b ih =>
    by_cases ht : T.card ≤ M
    · exact ⟨T,Subset.rfl,ht,Nat.le_mul_of_pos_left _ hb⟩
    have hp : 0 < b := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h,zero_add,mul_one] at hc
      exact ht hc
    obtain ⟨K,hk,hk'⟩ := exists_subset_card_eq (show M ≤ T.card by omega)
    have hrem : (T \ K).card ≤ M*b := by
      rw [card_sdiff_of_subset hk,hk']
      rw [Nat.mul_succ] at hc
      omega
    obtain ⟨A,ha,ha',h⟩ := ih hp hrem
    have hcnt : (T.biUnion id).card ≤ (K.biUnion id).card + ((T \ K).biUnion id).card := by
      apply le_trans _ (card_union_le _ _)
      rw [← union_biUnion,union_sdiff_of_subset hk]
    rcases le_total (K.biUnion id).card (A.biUnion id).card with hle | hle
    · exact ⟨A,ha.trans sdiff_subset,ha',by rw [Nat.succ_mul]; omega⟩
    · have hh := Nat.mul_le_mul_left b hle
      exact ⟨K,hk,hk'.le,by rw [Nat.succ_mul]; omega⟩

theorem keep_best {I : Type*} [DecidableEq I]
    {D : Finset (Finset I)} {T : Finset (Finset I)} {S : Finset I}
    (hd : 0 ≤ δ) (hd' : δ < 1)
    (ht : T ⊆ D) (hc : T.card ≤ M*groups δ) (hs : T.biUnion id ⊆ S)
    (he : ((S \ T.biUnion id).card:ℝ) ≤ δ/2*S.card) : represents D M δ S := by
  obtain ⟨A,ha,hM,hU⟩ := best_block (groups_pos hd hd') hc
  have hsub : A.biUnion id ⊆ T.biUnion id := biUnion_subset_biUnion_of_subset_left _ ha
  have h₀ : A.biUnion id ⊆ S := hsub.trans hs
  have hle : ((T.biUnion id).card:ℝ) ≤ (groups δ:ℝ)*(A.biUnion id).card := by exact_mod_cast hU
  have h₁ : (1-δ/2)*S.card ≤ ((T.biUnion id).card:ℝ) := by
    rw [card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)] at he
    linarith
  have hh : (1-δ)*S.card ≤ ((A.biUnion id).card:ℝ) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < groups δ from Nat.cast_pos.mpr (groups_pos hd hd'))
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (groups_cost hd') (by positivity)).trans (h₁.trans hle)
  refine ⟨A,ha.trans ht,hM,?_⟩
  rw [distance,sdiff_eq_empty_iff_subset.mpr h₀,card_empty,add_zero,
    card_sdiff_of_subset h₀,Nat.cast_sub (card_le_card h₀)]
  linarith

theorem partial_design (hjt : j ≤ t) (htn : t ≤ n)
    (h : n.choose j * (n.choose t - (n-j).choose (t-j))^(M*groups δ) <
      (n.choose t)^(M*groups δ)) (hd : 0 ≤ δ) (hd' : δ < 1)
    {H : Graph n k} (htail : ((tail j H).card:ℝ) ≤ δ/2*(solutions (edges n k) H).card) :
    represents (dictionary n k t) M δ (solutions (edges n k) H) := by
  obtain ⟨_,_,_,works⟩ := design_cover hjt htn h k
  obtain ⟨T,ht,hc,hs,he,_⟩ := works H
  exact keep_best hd hd' ht hc hs ((Nat.cast_le.mpr (card_le_card he)).trans htail)

end
end Typical.Partial
