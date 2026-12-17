import GuardSubset

/-!
# The whole Pareto frontier of total size and literal retention
-/
namespace Robust.Guards
open Finset Flagship.Projected Robust.Explicit Robust.Design Robust.Cube
open scoped Classical
noncomputable section
variable {V I : Type} [Fintype V] {k t d g w l : ℕ}
variable {H A B : Finset (Finset V)} {Z U E : Finset V} {f : Finset V → V} {C : Clause V} {F : CNF V}


theorem price (hk : 2 ≤ k) (hw : 5 ≤ w) (ht : 1 ≤ t)
    {G : CNF (Board k t w)} (hg : models G = models (original k t w)) :
    (original k t w).card+t ≤ G.card + (intersection G (original k t w)).card := by
  have hn : k < Fintype.card (Board k t w) := by
    change _ < Fintype.card (Fin t × cell k k w)
    rw [Fintype.card_prod,Fintype.card_fin]
    have hs := board_shape hk hw
    have hh : k+1 ≤ height (dim k w) k := hs.big.2.1.trans (Nat.le_self_pow (by omega) _)
    exact (hh.trans hs.visible_ge).trans (Nat.le_mul_of_pos_left _ ht)
  obtain ⟨F,he,hd,h⟩ := split_copies (fun C h => (original_width k t w C h).1) hn G
  refine ((optimal hk hw ht).2 F (he.trans hg) hd).trans ?_
  unfold intersection
  convert h using 1

theorem frontier (hk : 2 ≤ k) (hw : 5 ≤ w) (ht : 1 ≤ t) (b : ℕ) (hb : b ≤ t) :
    (∃ F : CNF (Board k t w),
      models F = models (original k t w) ∧ Width F (k+1) ∧
      F.card = (original k t w).card+b ∧ (intersection F (original k t w)).card = t-b) ∧
    ∀ F : CNF (Board k t w), models F = models (original k t w) →
      F.card ≤ (original k t w).card+b → t-b ≤ (intersection F (original k t w)).card := by
  let H := forbidden k (board k t w)
  have hu : ∀ E ∈ H, E.card = k := fun _ he => (mem_forbidden.mp he).1
  have he : inputs H = original k t w := rfl
  have hi : independent H = models (original k t w) :=
    (indep (board_uniform hk)).trans (original_models hk _ _).symm
  have hp : (original k t w).card = H.card := original_size _ _ _
  have hs := board_shape hk hw
  have hn : Nonempty (Board k t w) := by
    apply Fintype.card_pos_iff.mp
    change _ < Fintype.card (Fin t × cell k k w)
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_pos ht ((Nat.pow_pos (field_pos _)).trans_le hs.visible_ge)
  obtain ⟨⟨G,hG,hg,_,h₀⟩,hl⟩ := optimal hk hw ht
  obtain ⟨A,f,ha,hh⟩ := extract hu (show Exact H G from ⟨hG.trans hi.symm,hg⟩)
  obtain ⟨W,hW,_,hh'⟩ := build hu ha
  have h₁ := (hl W (hW.1.trans hi) hW.2).trans hh'
  have ht' : A.card = t := by omega
  obtain ⟨B,hB,hd⟩ := exists_subset_card_eq (s:=A) (n:=t-b) (by omega)
  have hg' := (mixed_models ha hB).trans hi
  obtain ⟨hF,hw',hc⟩ := mixed_size hu ha hB
  have hc' : (intersection (mixed H A B f) (original k t w)).card ≤ B.card := by
    unfold intersection
    rw [← he]
    convert hc using 1
  have hl' := price hk hw ht hg'
  refine ⟨⟨_,hg',hw',by omega,by omega⟩,?_⟩
  intro F hF' hF''
  have hpr := price hk hw ht hF'
  omega

end
end Robust.Guards
