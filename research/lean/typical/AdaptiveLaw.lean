import JointCharge

/-!
# A simultaneous strong converse at all resource levels
-/
namespace Typical.Budget
open Filter Finset Signal Induced Flagship.Projected Flagship.Grouping ProjectedDictionary
open scoped Classical Topology
noncomputable section
variable {n k : ℕ} {δ r e d c ε : ℝ} {M : ℕ → ℕ} {err : ℕ → ℝ}

theorem joint (hk : 2 ≤ k) (h : Profile.Lower k M err d)
    (hr : r < d) (hr' : r ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1) :
    WHP k (fun n H => Required H (M n) (err n) δ r) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (adaptive_lower hk h hr hd hd') (Eventually.of_forall fun _ => prob_nonneg _) ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  apply prob_mono
  intro H hH
  by_contra ht
  exact (mem_filter.mp hH).2 (required hd hd' hn hk hr' ht)

def Expensive (H : Graph n k) (M : ℕ) (e c : ℝ) : Prop :=
  ∀ {I : Type} {aux : I → Type} (J : Finset I) (F : ∀ i, CNF (Fin n ⊕ aux i)),
    J.card ≤ M → (∀ i ∈ J, Width (F i) k) →
    (distance (accepted J F) (solutions (edges n k) H) : ℝ) ≤
      e * (solutions (edges n k) H).card →
    ∃ i ∈ J, c*(n:ℝ)^k < ((F i).card:ℝ)*(1 + extra n k (usable (F i)))

theorem short_price {p a : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (h : (p:ℝ)*(1+extra n k a) ≤ c*(n:ℝ)^k) :
    price n k k a p δ ≤ (δ + c*(fee k δ+k))*(n:ℝ)^k := by
  have hf := fee_ge hδ hδ' k
  have he := extra_nonneg n k a
  have ht : fee k δ + k*extra n k a ≤ (1+extra n k a)*(fee k δ+k) := by
    linarith only [mul_nonneg he hf,Nat.cast_nonneg (α:=ℝ) k]
  rw [price,same]
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) p),
    mul_le_mul_of_nonneg_right h (add_nonneg hf (Nat.cast_nonneg k))]

theorem expensive {M : ℕ} {H : Graph n k} (h : Required H M e δ r)
    (hn : (n:ℝ)^k ≤ slack k*n.choose k)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 0 < c)
    (ht : (δ + c*(fee k δ+k))*slack k ≤ r*Real.log 2) :
    Expensive H M e c := by
  intro I aux J F hM hf he
  obtain ⟨i,hi,hs⟩ := h J F hM (fun _ => k) (fun _ _ => le_rfl) hf he
  refine ⟨i,hi,?_⟩
  by_contra! hp
  have hx := hs.trans_le (short_price hd hd' hp)
  have hh := fee_ge hd hd' k
  linarith only [hx,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) (n.choose k)),
    mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ δ + c*(fee k δ+k))]

theorem joint_order (hk : 2 ≤ k) (hd : 0 < d) (hd' : d ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ M err, Profile.Lower k M err d →
      WHP k (fun n H => Expensive H (M n) (err n) c) := by
  have he : 0 < d/4 := by positivity
  obtain ⟨δ,hδ,hδ',hs⟩ := choose_fee k he
  have hf := fee_ge hδ hδ' k
  have hkp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hsl := slack_pos k
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  let c := d/4*Real.log 2 / ((fee k δ + k)*slack k)
  have hc : 0 < c := by unfold c; positivity
  have hc' : c*((fee k δ+k)*slack k) = d/4*Real.log 2 := div_mul_cancel₀ _ (by positivity)
  have ht : (δ + c*(fee k δ+k))*slack k ≤ d/2*Real.log 2 := by linarith only [hs,hc']
  refine ⟨c,hc,?_⟩
  intro M err h
  apply (joint hk h (by linarith : d/2 < d) (by linarith) hδ hδ').mono
  filter_upwards [choose_size (by omega : 0 < k)] with n hn
  exact fun _ h₁ => expensive h₁ hn hδ hδ' hc ht

end
end Typical.Budget
