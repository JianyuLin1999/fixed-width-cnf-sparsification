import BadPieces

/-!
# Relative error for overlapping unions

The coefficient of the union size is kept. The inequality is useful
even for representations producing many false positives.
-/
namespace Robust
open Finset Typical
open scoped Classical
noncomputable section
variable {X : Type} [DecidableEq X] {S : Finset X} {A D : Finset (Finset X)}
  {M : ℕ} {δ τ π : ℝ} {u : Test}

def Inaccurate (τ π : ℝ) (S W : Finset X) :=
  ((W ∩ S).card:ℝ) ≤ τ*S.card + π*W.card

theorem weak (ht : 0 ≤ u.τ) (hp : 0 ≤ u.π) {W : Finset X}
    (h : ¬strong u S W) : Inaccurate u.τ u.π S W := by
  unfold strong at h
  have hc : hits W S = ((W ∩ S).card:ℝ) := by
    unfold hits
    congr 2
    ext x
    simp
  change ¬(u.τ*S.card < hits W S ∧ u.π*W.card < hits W S) at h
  rw [hc] at h
  unfold Inaccurate
  by_cases hh : ((W ∩ S).card:ℝ) ≤ u.τ*S.card
  · exact hh.trans (le_add_of_nonneg_right (by positivity))
  exact (le_of_not_gt fun h' => h ⟨lt_of_not_ge hh,h'⟩).trans
    (le_add_of_nonneg_left (by positivity))

theorem distance_identity (U S : Finset X) :
    (distance U S:ℝ) = S.card + (U.card:ℝ) - 2*(U ∩ S).card := by
  have hs : ((S \ U).card:ℝ)+(U ∩ S).card = S.card := by
    rw [inter_comm]
    exact_mod_cast card_sdiff_add_card_inter S U
  have hu : ((U \ S).card:ℝ)+(U ∩ S).card = U.card := by
    exact_mod_cast card_sdiff_add_card_inter U S
  rw [distance,Nat.cast_add]
  linarith only [hs,hu]

theorem union_bound (ht : 0 ≤ τ) (hp : 0 ≤ π) (hm : A.card ≤ M)
    (h : ∀ W ∈ A, Inaccurate τ π S W) :
    Inaccurate (M*τ) (M*π) S (A.biUnion id) := by
  let U := A.biUnion id
  have hi : U ∩ S ⊆ A.biUnion (fun W => W ∩ S) := by
    intro x hx
    obtain ⟨hu,hs⟩ := mem_inter.mp hx
    obtain ⟨W,hw,hxw⟩ := mem_biUnion.mp hu
    exact mem_biUnion.mpr ⟨W,hw,mem_inter.mpr ⟨hxw,hs⟩⟩
  have hl : ((U ∩ S).card:ℝ) ≤ ∑ W ∈ A, ((W ∩ S).card:ℝ) := by
    exact_mod_cast (card_le_card hi).trans card_biUnion_le
  have hu (W : Finset X) (hw : W ∈ A) : W ⊆ U := fun _ hx => mem_biUnion.mpr ⟨W,hw,hx⟩
  refine hl.trans ((sum_le_sum (g:=fun _ => τ*S.card + π*U.card)
    (fun W hw => (h W hw).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (hu W hw))) hp) _))).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity)).trans ?_
  change (M:ℝ)*(τ*S.card+π*U.card) ≤ M*τ*S.card+M*π*U.card
  exact le_of_eq (by ring)

theorem loss_bound (ht : 0 ≤ τ) (hp : 0 ≤ π) (hm : A.card ≤ M)
    (h : ∀ W ∈ A, Inaccurate τ π S W) :
    (1-2*M*τ)*S.card + (1-2*M*π)*(A.biUnion id).card ≤ (distance (A.biUnion id) S:ℝ) := by
  have hu := union_bound ht hp hm h
  unfold Inaccurate at hu
  rw [distance_identity]
  linarith only [hu]

theorem impossible (ht : 0 ≤ τ) (hp : 0 ≤ π) (hs : S.Nonempty)
    (h : ∀ W ∈ D, Inaccurate τ π S W)
    (h₁ : 2*M*τ < 1-δ) (h₂ : 2*M*π ≤ 1) :
    ¬represents D M δ S := by
  rintro ⟨A,hA,hm,he⟩
  have hv := (loss_bound ht hp hm (fun W hw => h W (hA hw))).trans he
  have h₃ := mul_lt_mul_of_pos_right h₁ (Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hs))
  have h₄ := mul_nonneg (sub_nonneg.mpr h₂) (Nat.cast_nonneg (α:=ℝ) (A.biUnion id).card)
  linarith only [hv,h₃,h₄]

end
end Robust
