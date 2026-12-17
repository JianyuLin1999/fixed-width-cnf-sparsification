import ShortIndex

/-!
# Covering a union of projected formulas by short records
-/
namespace Robust.Wide
open Finset Filter Scale Typical Typical.Budget Typical.ProjectedDictionary Flagship.Projected Flagship.Grouping
open scoped Classical Topology
noncomputable section
variable {V : Type} {n k w p a u v : ℕ} {s x b δ : ℝ}


variable {I : Type} {aux : I → Type}

theorem covers (F : CNF (Fin n ⊕ V)) (hn : k ≤ n) (hk : 2 ≤ k)
    (hs : 0 ≤ s) (hr : 1 ≤ Scale.ratio n s) (hd : 0 < δ) (hd' : δ ≤ 1/4)
    (hw : k ≤ w) (hf : Width F w)
    (hc : inexpensive n k (usable F) F.card (level n s) δ ∨
      (F.card:ℝ)*tariff n k w (usable F) (level n s) δ ≤ δ*demand n k (level n s)) :
    Splits (piece F) (catalogue n k (level n s) δ) (Real.exp (allowance n s)) := by
  have hnp : 0 < n := by omega
  have hx := hr.trans (level_ge hr)
  rcases hc with h|h
  · obtain ⟨B,hB,hc,hu⟩ := projected_cover F (length_pos hnp k (usable F) hx)
      (one_le_pow₀ (n:=k) hx)
    exact ⟨B,hB.trans (in_entry hnp hk hx (level_le _ _) hd (hd'.trans (by norm_num))
      ((usable_cap F).trans (Nat.sub_le _ _)) h),hc.trans (leaves hk hnp hs hr hd' h),hu⟩
  refine ⟨{piece F},singleton_subset_iff.mpr (mem_union_right _
    (Budget.eligible hn hk hx (level_le n s) hd hd' hw hf h)),?_,by simp⟩
  rw [card_singleton,Nat.cast_one]
  exact Real.one_le_exp (zero_le_one.trans (allowance_one hnp hs))

theorem join {D : Dictionary n} {r : ℝ} (J : Finset I) (F : ∀ i, CNF (Fin n ⊕ aux i))
    (hM : (J.card:ℝ) ≤ Real.exp s)
    (h : ∀ i ∈ J, Splits (piece (F i)) D (Real.exp r)) :
    Splits (accepted J F) D (Real.exp (s+r)) := by
  unfold Splits at h
  choose! B hB hC hU using h
  refine ⟨J.biUnion B,biUnion_subset.mpr hB,?_,?_⟩
  · refine (Nat.cast_le.mpr (card_biUnion_le (s:=J) (t:=B))).trans ?_
    rw [Nat.cast_sum,Real.exp_add]
    refine (sum_le_sum hC).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le
  ext x
  simp only [accepted,mem_biUnion,id_eq]
  constructor
  · rintro ⟨U,⟨i,hi,hu⟩,hx⟩
    exact ⟨i,hi,by rw [← hU i hi]; exact mem_biUnion.mpr ⟨U,hu,hx⟩⟩
  rintro ⟨i,hi,hx⟩
  rw [← hU i hi] at hx
  obtain ⟨U,hu,h⟩ := mem_biUnion.mp hx
  exact ⟨U,⟨i,hi,hu⟩,h⟩

end
end Robust.Wide
