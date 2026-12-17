import SparseLetters

/-!
# Uniform avoidance over a prescribed set of positive density
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
open Typical.Boxes
variable {X Y I : Type} [Fintype X] [Fintype I]

variable [NeZero h]

theorem flat_miss (A : Finset (Fin h)) :
    (urn h).E (fun x => flag (x ∉ A)) = 1 - A.card/(h:ℝ) := by
  have hp : 0 < (h:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hs : (univ.filter (· ∉ A)) = Aᶜ := by ext; simp
  rw [Typical.Boxes.Law.E]
  change (∑ x : Fin h, (Fintype.card (Fin h):ℝ)⁻¹ * flag (x ∉ A)) = _
  rw [←mul_sum,sum_flags,hs,card_compl,Fintype.card_fin,Nat.cast_sub]
  · field_simp
  · exact (card_le_univ A).trans_eq (Fintype.card_fin _)

theorem avoid {A : Finset (Fin h)} (ha : ρ*h ≤ (A.card:ℝ)) :
    (draw N h).E (fun w => flag (Disjoint A (rowset w))) ≤
      Real.exp (-ρ*N) := by
  have he : ∀ w : Row N h, flag (Disjoint A (rowset w)) = ∏ i, flag (w i ∉ A) := by
    intro w
    by_cases hw : Disjoint A (rowset w)
    · rw [yes hw]
      exact (prod_eq_one (fun i hi => yes (disjoint_left.mp hw.symm
        (mem_image.mpr ⟨i,hi,rfl⟩)))).symm
    obtain ⟨x,hx,hv⟩ := not_disjoint_iff.mp hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact (no hw).trans (prod_eq_zero hi (no (not_not.mpr hx))).symm
  simp_rw [he]
  rw [draw,Typical.Boxes.Law.same _ _ (fun x => flag (x ∉ A)),card_univ,
    Fintype.card_fin,mul_comm,Real.exp_nat_mul]
  refine pow_le_pow_left₀ ((urn h).pos (fun _ => flag_nn _)) ?_ N
  rw [flat_miss]
  have hl : ρ ≤ (A.card:ℝ)/h := (le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _)))).mpr ha
  linarith only [hl,Real.add_one_le_exp (-ρ)]

theorem flag_exists {J : Type} (μ : Typical.Boxes.Law X) (A : Finset J)
    (P : J → X → Prop) (hc : ∀ j ∈ A, μ.E (fun x => flag (P j x)) ≤ p) :
    μ.E (fun x => flag (∃ j ∈ A, P j x)) ≤ (A.card:ℝ) * p := by
  refine le_trans (μ.mono (g := fun x => ∑ j ∈ A, flag (P j x)) ?_) ?_
  · intro x
    by_cases h : ∃ j ∈ A, P j x
    · rw [yes h]
      obtain ⟨j,hj,he⟩ := h
      exact (yes he).symm.trans_le (single_le_sum (fun l (_ : l ∈ A) => flag_nn (P l x)) hj)
    rw [no h]
    exact sum_nonneg fun _ _ => flag_nn _
  rw [μ.sum _ (fun j x => flag (P j x))]
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul _ _ _ hc

end
end Flagship.Binary
