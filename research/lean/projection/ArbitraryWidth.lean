import JoinedRecords
import ExtraLeaves

/-!
# A single extremal instance for both width-sensitive and width-free costs
-/
namespace Robust.Wide
open Finset Filter Scale Typical Typical.Budget Typical.ProjectedDictionary Flagship.Projected Flagship.Grouping
open scoped Classical Topology
noncomputable section
variable {V : Type} {n k w p a u v : ℕ} {s x b δ : ℝ}


def Forces (H : Graph n k) (s δ : ℝ) :=
  ∀ {I : Type} {aux : I → Type} (J : Finset I) (F : ∀ i, CNF (Fin n ⊕ aux i)),
    (J.card:ℝ) ≤ Real.exp s → ∀ w : I → ℕ, (∀ i ∈ J, k ≤ w i) → (∀ i ∈ J, Width (F i) (w i)) →
    ∀ e : ℝ, e < 1-(n:ℝ)⁻¹ →
      (distance (accepted J F) (solutions (edges n k) H) : ℝ) ≤ e*(solutions (edges n k) H).card →
      ∃ i ∈ J, δ*demand n k (level n s) <
        (F i).card*tariff n k (w i) (usable (F i)) (level n s) δ ∧
        δ*basic n k (level n s) < (F i).card*(n+usable (F i):ℝ)

theorem decisive (hn : k ≤ n) (hk : 2 ≤ k) (hs : 0 ≤ s) (hr : 1 ≤ Scale.ratio n s)
    (hd : 0 < δ) (hd' : δ ≤ 1/4)
    (he : 3*((k:ℝ)+1)*n ≤ δ*demand n k (level n s))
    (h : Reserve n k s ((enlargement k+8)*δ)) :
    ∃ H : Graph n k, Cube.Occurs H ∧ Forces H s δ := by
  obtain ⟨H,hH,hh⟩ := h (catalogue _ _ _ _) (catalogue_count (by omega) hk
    (hr.trans (level_ge hr)) (level_le n s) hd (hd'.trans (by norm_num)) he)
  refine ⟨H,hH,?_⟩
  intro I aux J F hM v hw hf e he' herr
  by_contra! h'
  have h₁ : ∀ i ∈ J, Splits (piece (F i)) (catalogue n k (level n s) δ)
      (Real.exp (allowance n s)) := by
    intro i hi
    apply covers (F i) hn hk hs hr hd hd' (hw i hi) (hf i hi)
    exact or_iff_not_imp_right.mpr (fun ht => h' i hi (lt_of_not_ge ht))
  obtain ⟨B,hB,hc,hu⟩ := join J F hM h₁
  exact hh _ _ hc he' ⟨B,hB,le_rfl,by rwa [hu]⟩

theorem two_prices (hk : 2 ≤ k) :
    ∃ c δ : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < δ ∧ δ ≤ 1/4 ∧
      ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, 0 ≤ s → s ≤ c*n →
        1 ≤ level n s ∧ ∃ H : Graph n k, Cube.Occurs H ∧ Forces H s δ := by
  obtain ⟨c,b,hc,hc',hb,hb',h⟩ := reserve_all hk
  let δ := b/(enlargement k+8)
  let L := 3*((k:ℝ)+1)
  have ht : 0 < enlargement k+8 := by linarith only [enlargement_ge k]
  have hd : 0 < δ := div_pos hb ht
  have hd' : δ ≤ 1/4 := (div_le_iff₀ ht).mpr (by linarith only [hb',enlargement_ge k])
  have hl : 0 < L := by unfold L; positivity
  obtain ⟨c',hc₁,_,h₁⟩ := large (le_max_left 1 (δ/L)⁻¹)
  refine ⟨min c c',δ,lt_min hc hc₁,(min_le_left _ _).trans hc',hd,hd',?_⟩
  filter_upwards [h,h₁,eventually_ge_atTop k] with n hn ht' hkn
  intro s hs h₀
  have ha : s ≤ c*n := h₀.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have ha' : s ≤ c'*n := h₀.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  obtain ⟨hr,hh⟩ := hn s ha
  have hx := hr.trans (level_ge hr)
  have hx' := (le_max_right _ _).trans (ht' s ha').2
  have he := absorbed hk (div_pos hd hl) hx hx' (level_le _ _)
  rw [div_mul_eq_mul_div,le_div_iff₀ hl,mul_comm] at he
  refine ⟨hx,decisive hkn hk hs hr hd hd' he ?_⟩
  rwa [show (enlargement k+8)*δ=b by unfold δ; exact mul_div_cancel₀ b ht.ne']

end
end Robust.Wide
