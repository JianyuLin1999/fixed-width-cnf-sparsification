import JointBook

/-!
# One hard positive input against all piecewise choices of representation
-/
namespace Robust.Budget
open Finset Filter Scale Typical Typical.Budget Typical.ProjectedDictionary Flagship.Projected Flagship.Grouping
open scoped Classical Topology
noncomputable section
variable {n k w p a : ℕ} {s x b δ : ℝ}

def Required (H : Graph n k) (s δ : ℝ) :=
  ∀ {I : Type} {aux : I → Type} (J : Finset I) (F : ∀ i, CNF (Fin n ⊕ aux i)),
    (J.card:ℝ) ≤ Real.exp s → ∀ w : I → ℕ, (∀ i ∈ J, k ≤ w i) → (∀ i ∈ J, Width (F i) (w i)) →
    ∀ e : ℝ, e < 1-(n:ℝ)⁻¹ →
      (distance (accepted J F) (solutions (edges n k) H) : ℝ) ≤ e*(solutions (edges n k) H).card →
      ∃ i ∈ J, δ*demand n k (level n s) <
        (F i).card*tariff n k (w i) (usable (F i)) (level n s) δ

theorem from_book (hn : k ≤ n) (hk : 2 ≤ k)
    (hx : 1 ≤ level n s) (hd : 0 < δ) (hd' : δ ≤ 1/4)
    (he : 3*((k:ℝ)+1)*n ≤ δ*demand n k (level n s))
    (h : Hard n k s (4*δ)) :
    ∃ H : Graph n k, Cube.Occurs H ∧ Required H s δ := by
  obtain ⟨H,hH,hh⟩ := h (variableBook _ _ _ _) (variable_count (by omega) hk hx
    (level_le n s) hd (hd'.trans (by norm_num)) he)
  refine ⟨H,hH,?_⟩
  intro I aux J F hM v hw hf e he' herr
  by_contra! h'
  have h₁ : ∀ i ∈ J, piece (F i) ∈ variableBook n k (level n s) δ :=
    fun i hi => eligible hn hk hx (level_le _ _) hd hd' (hw i hi) (hf i hi) (h' i hi)
  let A := J.image fun i => piece (F i)
  have ha : A ⊆ variableBook n k (level n s) δ := by
    intro U hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact h₁ i hi
  have hu : A.biUnion id = accepted J F := by ext; simp [A,accepted]
  exact hh _ _ hM he' ⟨A,ha,card_image_le,by rwa [hu]⟩

theorem adverse (hk : 2 ≤ k) :
    ∃ c δ : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < δ ∧ δ ≤ 1/4 ∧
      ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, s ≤ c*n →
        1 ≤ level n s ∧ ∃ H : Graph n k, Cube.Occurs H ∧ Required H s δ := by
  obtain ⟨c,b,hc,hc',hb,hb',h⟩ := global_lower hk
  let δ := b/4
  let L := 3*((k:ℝ)+1)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1/4 := by unfold δ; linarith only [hb']
  have hl : 0 < L := by unfold L; positivity
  obtain ⟨c',hc₁,_,h₁⟩ := large (le_max_left 1 (δ/L)⁻¹)
  refine ⟨min c c',δ,lt_min hc hc₁,(min_le_left _ _).trans hc',hd,hd',?_⟩
  filter_upwards [h,h₁,eventually_ge_atTop k] with n hn ht hkn
  intro s hs
  have ha : s ≤ c*n := hs.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have ha' : s ≤ c'*n := hs.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  obtain ⟨hx,_,hh⟩ := hn s ha
  have hx' := (le_max_right _ _).trans (ht s ha').2
  have he := absorbed hk (div_pos hd hl) hx hx' (level_le _ _)
  rw [div_mul_eq_mul_div,le_div_iff₀ hl,mul_comm] at he
  refine ⟨hx,from_book hkn hk hx hd hd' he ?_⟩
  rwa [show 4*δ=b by unfold δ; ring]

end
end Robust.Budget
