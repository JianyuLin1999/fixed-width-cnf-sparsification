import AdaptiveMenu

/-!
# An arbitrary union with a different budget on each piece
-/
namespace Typical.Budget
open Filter Finset Signal Induced Flagship.Projected Flagship.Grouping ProjectedDictionary
open scoped Classical Topology
noncomputable section
variable {n k w p a M : ℕ} {r δ e : ℝ}

theorem fee_min (hd : 0 < δ) (hd' : δ ≤ 1) (w : ℕ) :
    (w:ℝ)*Real.log 2 ≤ fee w δ := by
  rw [fee,← Real.log_pow]
  apply Real.log_le_log (by positivity)
  exact (le_mul_of_one_le_left (by positivity)
    (le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) w))).trans
      (le_div_self (zero_le_one.trans (alphabet_ge w)) hd hd')

theorem fits (hd : 0 < δ) (hd' : δ ≤ 1) (hn : 0 < n) (hr : r ≤ 1)
    (hc : price n k w a p δ ≤ r*n.choose k*Real.log 2) :
    p*w ≤ n^k := by
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  have ht : (p:ℝ)*w*Real.log 2 ≤ (n:ℝ)^k*Real.log 2 := by
    calc
      _ = (p:ℝ)*(w*Real.log 2) := by ring
      _ ≤ (p:ℝ)*(fee w δ+charge n k w a) :=
        mul_le_mul_of_nonneg_left ((fee_min hd hd' w).trans
          (le_add_of_nonneg_right (charge_ge hn k w a))) (by positivity)
      _ ≤ price n k w a p δ := le_add_of_nonneg_left (by positivity)
      _ ≤ _ := hc
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_left (by positivity) hr).trans
          (by exact_mod_cast Nat.choose_le_pow n k)) hl.le
  exact_mod_cast le_of_mul_le_mul_right ht hl

theorem finite_piece {A : Type} {F : CNF (Fin n ⊕ A)}
    (hd : 0 < δ) (hd' : δ ≤ 1) (hn : k ≤ n) (hk : 1 ≤ k) (hr : r ≤ 1)
    (hw : k ≤ w) (hf : Width F w) (hp : F.card ≤ p) (ha : (active F).card ≤ a)
    (hc : price n k w a p δ ≤ r*n.choose k*Real.log 2) :
    piece F ∈ adaptive n k δ r := by
  have hn' := hk.trans hn
  have hs := fits hd hd' hn' hr hc
  have hp' : p ≤ n^k := (Nat.le_mul_of_pos_right _ (hk.trans hw)).trans hs
  by_cases h : 0 < p
  · exact join (book_mem hf hp ha) hw ((Nat.le_mul_of_pos_left _ h).trans hs) hp' hc
  have hp₀ : p = 0 := by omega
  have he : F = ∅ := card_eq_zero.mp (by omega)
  have hw' : Width F k := by simp [he,Width]
  have hk' : k ≤ n^k := hn.trans (Nat.le_self_pow (by omega) n)
  exact join (book_mem hw' hp ha) le_rfl hk' hp' (by simpa [hp₀,price] using hc)

theorem list_family {I : Type} {aux : I → Type} (H : Graph n k)
    (J : Finset I) (F : ∀ i, CNF (Fin n ⊕ aux i)) (hM : J.card ≤ M)
    (hf : ∀ i ∈ J, piece (F i) ∈ adaptive n k δ r)
    (herr : (distance (accepted J F) (solutions (edges n k) H) : ℝ) ≤
      e * (solutions (edges n k) H).card) :
    H ∈ successes (edges n k) (adaptive n k δ r) M e := by
  let D := J.image fun i => piece (F i)
  have hd : D ⊆ adaptive n k δ r := by
    intro U hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact hf i hi
  have he : D.biUnion id = accepted J F := by ext x; simp [D,accepted]
  exact mem_filter.mpr ⟨mem_univ _,D,hd,card_image_le.trans hM,he.symm ▸ herr⟩

theorem variable_width {I : Type} {aux : I → Type} [∀ i, Fintype (aux i)]
    (hd : 0 < δ) (hd' : δ ≤ 1) (hn : k ≤ n) (hk : 1 ≤ k) (hr : r ≤ 1)
    (H : Graph n k) (J : Finset I) (F : ∀ i, CNF (Fin n ⊕ aux i)) (hM : J.card ≤ M)
    (w : I → ℕ) (hw : ∀ i ∈ J, k ≤ w i) (hf : ∀ i ∈ J, Width (F i) (w i))
    (hc : ∀ i ∈ J, price n k (w i) (Fintype.card (aux i)) (F i).card δ ≤
      r*n.choose k*Real.log 2)
    (herr : (distance (accepted J F) (solutions (edges n k) H) : ℝ) ≤
      e * (solutions (edges n k) H).card) :
    H ∈ successes (edges n k) (adaptive n k δ r) M e :=
  list_family H J F hM (fun i hi => finite_piece hd hd' hn hk hr (hw i hi) (hf i hi)
    le_rfl (card_le_univ _) (hc i hi)) herr

end
end Typical.Budget
