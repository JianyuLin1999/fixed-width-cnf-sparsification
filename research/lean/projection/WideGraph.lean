import CappedGraph

/-!
# Every small deletion leaves a vertex of large current degree
-/
namespace Robust
open Finset
open scoped Classical
noncomputable section
variable {L R : Type} [Fintype L] [Fintype R] {G E : Matrix L R} {B C : ℕ}
  {J ρ z : ℝ} {U : Finset L} {V : Finset R}

def Wide (G : Matrix L R) (ρ z : ℝ) : Prop :=
  ∀ U V, thin ρ U → thin ρ V → ∃ a, a ∉ U ∧ z ≤ (rows G a \ V).card

theorem dense_after_removal (hc : Caps L R B C J) (hr : 0 < ρ)
    (hl : limited Prod.fst B G) (hr' : limited Prod.snd C G)
    (hg : 4*ρ*J ≤ G.card) (hu : thin ρ U) (hv : thin ρ V) :
    ρ*J ≤ (remain G U V).card := by
  have h₁ := Nat.cast_le (α:=ℝ) |>.mpr (cost_delete hl hr' U V)
  push_cast at h₁
  have h₂ := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) B)
  have h₃ := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α:=ℝ) C)
  rw [mul_assoc,hc.left] at h₂
  rw [mul_assoc] at h₃
  linarith only [h₁,h₂,h₃,hg,mul_le_mul_of_nonneg_left hc.upper hr.le]

omit [Fintype R] in
theorem rows_total (G : Matrix L R) : (G.card:ℝ) = ∑ a : L, ((rows G a).card:ℝ) := by
  have hh : Set.MapsTo (Prod.fst : L × R → L) (↑G) (↑(univ : Finset L)) :=
    fun _ _ => mem_univ _
  rw [card_eq_sum_card_fiberwise hh,Nat.cast_sum]
  simp only [row_size,fibre]

omit [Fintype R] in
theorem degree [Nonempty L] (hz : 0 < z)
    (hh : size L*z ≤ (remain G U V).card) : ∃ a, a ∉ U ∧ z ≤ (rows G a \ V).card := by
  by_contra! he
  rw [rows_total] at hh
  have h : ∑ a : L, ((rows (remain G U V) a).card:ℝ) < ∑ _a : L, z := by
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro a _
    rw [remain_rows]
    split_ifs with ha
    · simpa
    exact he a ha
  rw [sum_const,card_univ,nsmul_eq_mul] at h
  exact h.not_ge hh

theorem wide_core [Nonempty L] (hc : Caps L R B C J)
    (hr : 0 < ρ) (hr' : 4*ρ ≤ 1) (he : ¬ Sparse E ρ J) :
    ∃ G ⊆ E, (G.card:ℝ) ≤ J ∧ Wide G ρ (ρ*B) := by
  have hj : 0 ≤ J := hc.left ▸ mul_nonneg (size_nn L) (Nat.cast_nonneg B)
  obtain ⟨G,hg,hl,hl',hs⟩ := extract hc hj hr hr' he
  refine ⟨G,hg,?_,?_⟩
  · rw [← hc.left,size]
    exact_mod_cast hl.total
  intro U V hu hv
  refine degree (mul_pos hr (Nat.cast_pos.mpr hc.pos)) ?_
  rw [mul_left_comm,hc.left]
  exact dense_after_removal hc hr hl hl' hs hu hv

end
end Robust
