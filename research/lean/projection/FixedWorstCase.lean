import AdaptiveWorstCase

/-!
# The lower tradeoff at fixed width with one budget per piece
-/
namespace Robust.Budget
open Finset Filter Scale Typical Typical.Budget Typical.ProjectedDictionary Flagship.Projected Flagship.Grouping
open scoped Classical Topology
noncomputable section
variable {n k w p a : ℕ} {s x b δ : ℝ}

variable {H : Graph n k} {c : ℝ}

def Necessary (H : Graph n k) (s b : ℝ) :=
  ∀ {I : Type} {aux : I → Type} (J : Finset I) (F : ∀ i, CNF (Fin n ⊕ aux i)),
    (J.card:ℝ) ≤ Real.exp s → (∀ i ∈ J, Width (F i) k) →
      ∀ e : ℝ, e < 1-(n:ℝ)⁻¹ →
      (distance (accepted J F) (solutions (edges n k) H) : ℝ) ≤ e*(solutions (edges n k) H).card →
      ∃ i ∈ J, b*demand n k (level n s) <
        (F i).card*(depth n (level n s)+extra n k (usable (F i)))

theorem to_fixed (hk : 2 ≤ k) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hx : 1 ≤ level n s) (h : Required H s δ) : Necessary H s (δ/(fee k δ+k)) := by
  have hp : 0 < fee k δ+k :=
    add_pos_of_nonneg_of_pos (fee_ge hd hd' _) (by exact_mod_cast (by omega : 0 < k))
  intro I aux J F hJ hw e he herr
  obtain ⟨i,hi,hh⟩ := h J F hJ (fun _ => k) (fun _ _ => le_rfl) hw e he herr
  have hu := fixed_upper (by omega : 1 ≤ k) hx (level_le n s) hd hd' (usable (F i))
  refine ⟨i,hi,?_⟩
  rw [div_mul_eq_mul_div,div_lt_iff₀ hp]
  linarith only [hh,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) (F i).card)]

theorem fixed_lower (hk : 2 ≤ k) :
    ∃ c b : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < b ∧ ∀ᶠ n : ℕ in atTop,
      ∀ s : ℝ, s ≤ c*n → 1 ≤ level n s ∧
        ∃ H : Graph n k, Cube.Occurs H ∧ Necessary H s b := by
  obtain ⟨c,δ,hc,hc',hd,hd',h⟩ := adverse hk
  have h₁ := hd'.trans (by norm_num : (1:ℝ)/4 ≤ 1)
  refine ⟨c,δ/(fee k δ+k),hc,hc',div_pos hd (add_pos_of_nonneg_of_pos
    (fee_ge hd h₁ _) (by exact_mod_cast (by omega : 0 < k))),?_⟩
  filter_upwards [h] with n hn
  intro s hs
  obtain ⟨hx,H,hH,hh⟩ := hn s hs
  exact ⟨hx,H,hH,to_fixed hk hd h₁ hx hh⟩

theorem monotone (hn : 0 < n) {a' : ℕ} (ha : a ≤ a') :
    extra n k a ≤ extra n k a' := by
  unfold extra
  apply Real.log_le_log (by positivity)
  gcongr

theorem Necessary.common {I : Type} {aux : I → Type} (h : Necessary H s b) (hn : 0 < n)
    (J : Finset I) (F : ∀ i, CNF (Fin n ⊕ aux i))
    (hM : (J.card:ℝ) ≤ Real.exp s) (hw : ∀ i ∈ J, Width (F i) k)
    (ha : ∀ i ∈ J, usable (F i) ≤ a) (e : ℝ) (he : e < 1-(n:ℝ)⁻¹)
    (herr : (distance (accepted J F) (solutions (edges n k) H) : ℝ) ≤ e*(solutions (edges n k) H).card) :
    ∃ i ∈ J, b*demand n k (level n s) < (F i).card*(depth n (level n s)+extra n k a) := by
  obtain ⟨i,hi,ht⟩ := h J F hM hw e he herr
  exact ⟨i,hi,ht.trans_le (mul_le_mul_of_nonneg_left (add_le_add_right
    (monotone hn (ha i hi)) _) (by positivity))⟩

end
end Robust.Budget
