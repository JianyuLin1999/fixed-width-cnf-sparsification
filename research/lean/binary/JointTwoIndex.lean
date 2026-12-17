import JointTwoTree

/-!
# A single disjoint partition for all four conventions
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {F G : CNF n} {S U : Set (Assignment n)} {i j : Fin n} {b₁ b₂ : Bool} {c : Clause n}


def JointAt (ε D : ℝ) :=
  ∀ᶠ n : ℕ in atTop, ∀ F : CNF n, width 2 F →
    ∃ (M : ℕ) (G : Fin M → CNF n), (M:ℝ) ≤ (2:ℝ)^(ε*n) ∧ covered G = sol F ∧
      (∀ i j x, x ∈ sol (G i) → x ∈ sol (G j) → i = j) ∧
      ∀ i, Sized D (8*D) (G i) ∧ (Containers.literalCount (G i):ℝ) ≤ n * (2*D) ∧
        ∀ v, (Containers.variableOcc (G i) v:ℝ) ≤ 8*D

theorem double_count (hw : width 2 G) : Containers.literalCount G ≤ 2*G.card := by
  unfold Containers.literalCount
  exact (sum_le_card_nsmul _ _ _ hw).trans_eq (by simp [Nat.mul_comm])

theorem joint_rate (hD : 0 < D) (hx : 2 ≤ x)
    (hr : 2/x + Real.log x / (8*D) < ε * Real.log 2)
    (hc : D+x+1 ≤ C) : JointAt ε C := by
  let a := ε * Real.log 2 - (2/x + Real.log x / (8*D))
  have ha : 0 < a := sub_pos.mpr hr
  have he := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (Real.log x/a)
  filter_upwards [he,eventually_gt_atTop 0] with n hn hn'
  intro F hw
  obtain ⟨B,hB,hp,hu⟩ := joint_partition F hw hn' hD hx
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
    obtain ⟨hw',hn,hv⟩ := hB.size _ (e i).property
    have hh := hn.trans (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
    have h8 : 8*(D+x+1) ≤ 8*C := by linarith
    refine ⟨⟨hw',hh,fun l => (hv l).trans h8⟩,?_,fun l => (hu _ (e i).property l).trans h8⟩
    have ht : (Containers.literalCount (e i).val:ℝ) ≤ 2 * ((e i).val.card:ℝ) := by
      exact_mod_cast double_count hw'
    linarith only [ht,hh]

end
end Flagship.Binary
