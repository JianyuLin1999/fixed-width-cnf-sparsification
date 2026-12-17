import PositiveHost

/-!
# Relating the exact uniform host to a sliced dictionary
-/
namespace Robust.Cube
open Finset
open scoped Classical
noncomputable section
variable {I V W A B : Type} {k n : ℕ}

open Typical
variable [Fintype V] [Fintype W] [Fintype A] [DecidableEq A]

def assign (f : Fin n ≃ (V ⊕ W)) (e : Finset V ≃ A) :
    A × Finset W ≃ Point n :=
  (((e.symm).prodCongr (Equiv.refl _)).trans (split V W).symm).trans f.finsetCongr.symm

omit [Fintype A] [DecidableEq A] in
theorem assign_zero (f : Fin n ≃ (V ⊕ W)) (e : Finset V ≃ A)
    (a : A) (b : Finset W) [DecidableEq (V ⊕ W)] :
    split V W ((assign f e (a,b)).image f) = (e.symm a,b) := by
  have h (U : Point n) : U.image f = f.finsetCongr U := by
    rw [Equiv.finsetCongr_apply,map_eq_image]
    rfl
  rw [h]
  simp only [assign,Equiv.trans_apply,Equiv.prodCongr_apply,Equiv.apply_symm_apply]
  rfl

omit [Fintype A] [DecidableEq A] in
theorem assignment (f : Fin n ≃ (V ⊕ W)) (e : Finset V ≃ A) (S : Finset A)
    (h : Uniform k (fun Z => e Z ∈ S)) (a : A) (b : Finset W) :
    assign f e (a,b) ∈ solutions (edges n k) (graph k f (filled W k fun Z => e Z ∈ S)) ↔
      a ∈ S ∧ b ∈ unused W k := by
  rw [graph_iff (fill_uniform h)]
  change (e (split V W _).1 ∈ S ∧ (split V W _).2.card < k) ↔ _
  simp [assign_zero,unused]

def fixed (k : ℕ) (f : Fin n ≃ (V ⊕ W)) (e : Finset V ≃ A) (D : Dictionary n) :=
  library (assign f e) (unused W k) D

theorem fixed_card (k : ℕ) (f : Fin n ≃ (V ⊕ W)) (e : Finset V ≃ A) (D : Dictionary n) :
    (fixed k f e D).card ≤ 2^n*D.card := by
  have hc := Fintype.card_congr f
  rw [Fintype.card_fin,Fintype.card_sum] at hc
  refine le_trans (library_card _ _ _) (Nat.mul_le_mul_right _
    (le_trans (card_le_univ _) ?_))
  rw [Fintype.card_finset]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem host_hard {k M : ℕ} {δ : ℝ} (f : Fin n ≃ (V ⊕ W)) (e : Finset V ≃ A)
    {S : Finset A} {D : Dictionary n} (h : Uniform k (fun Z => e Z ∈ S)) (hk : 0 < k)
    (hh : ¬represents (fixed k f e D) M δ S) :
    ¬represents D M δ (solutions (edges n k) (graph k f (filled W k fun Z => e Z ∈ S))) := by
  intro hc
  exact hh (freeze (unused_nonempty W hk) (assignment f e _ h) hc)

end
end Robust.Cube
