import EnvelopeTree

/-!
# A common small error in the leaf density and the occurrence profile
-/
namespace Flagship.Binary.Paper
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {F G : CNF n} {S U : Set (Assignment n)} {i j : Fin n} {b₁ b₂ : Bool} {c : Clause n}


def Upper (ε α : ℝ) :=
  ∀ᶠ n : ℕ in atTop, ∀ F : CNF n, width 2 F →
    ∃ (M : ℕ) (G : Fin M → CNF n), (M:ℝ) ≤ (2:ℝ)^(ε*n) ∧ covered G = sol F ∧
      (∀ i j x, x ∈ sol (G i) → x ∈ sol (G j) → i = j) ∧
      ∀ i, width 2 (G i) ∧ ∃ θ ∈ Set.Icc (0:ℝ) 1, Box (G i) θ (scale ε) (α*scale ε)

theorem relax {θ : ℝ} (he : θ ∈ Set.Icc (0:ℝ) 1) (ha : Box G θ (8*D) (x+2))
    (h₁ : 0 ≤ α*scale ε) (hc : 8*D ≤ scale ε + α*scale ε/2) (hx : x+2 ≤ α*scale ε/2) :
    Box G θ (scale ε) (α*scale ε) := by
  obtain ⟨hm,U,hU,hd,hg⟩ := ha
  have hf : θ*(1-θ) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg he.1 (sub_nonneg.mpr he.2), by nlinarith [sq_nonneg (θ-1/2)]⟩
  refine ⟨hm.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)),U,hU,
    fun i => (hd i).trans ?_,fun i hi => (hg i hi).trans (by linarith)⟩
  · linarith only [h₁,hx,mul_le_mul_of_nonneg_left hc hf.1,
      mul_le_mul_of_nonneg_right hf.2 h₁]
  linarith only [hx,mul_le_mul_of_nonneg_left hc he.1,mul_le_mul_of_nonneg_right he.2 h₁]

theorem curve_rate (hD : 0 < D) (hx : 2 ≤ x)
    (hr : 2/x + Real.log x / (8*D) < ε * Real.log 2)
    (h₁ : 0 ≤ α*scale ε) (hc : 8*D ≤ scale ε + α*scale ε/2)
    (hx' : x+2 ≤ α*scale ε/2) : Upper ε α := by
  let a := ε * Real.log 2 - (2/x + Real.log x / (8*D))
  have ha : 0 < a := sub_pos.mpr hr
  have he := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (Real.log x/a)
  filter_upwards [he,eventually_gt_atTop 0] with n hn hn'
  intro F hw
  obtain ⟨B,hB,hp,hu⟩ := curve_partition F hw hn' hD hx
  let e := B.equivFin.symm
  refine ⟨_,fun i => (e i).val,hp.trans ?_,?_,?_,?_⟩
  · rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),envelope,Real.exp_le_exp,Nat.cast_zero]
    have ht := (div_le_iff₀ ha).mp hn
    unfold a at ht
    simp only [div_eq_mul_inv] at ht ⊢
    linarith only [ht]
  · ext x
    constructor
    · rintro ⟨i,hi⟩
      exact hB.sound _ (e i).property hi
    · intro h
      obtain ⟨G,hG,hg⟩ := hB.complete x h
      refine ⟨e.symm ⟨G,hG⟩,?_⟩
      simpa only [Equiv.apply_symm_apply] using hg
  · intro i j x hi hj
    exact e.injective (Subtype.ext (hB.unique _ (e i).property _ (e j).property x hi hj))
  · intro i
    obtain ⟨θ,ht,hd⟩ := hu _ (e i).property
    exact ⟨(hB.size _ (e i).property).1,θ,ht,relax ht hd h₁ hc hx'⟩

end
end Flagship.Binary.Paper
