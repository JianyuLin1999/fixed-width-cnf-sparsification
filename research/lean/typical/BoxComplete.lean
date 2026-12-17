import SweepCost

/-!
# Completing an efficient plan by one final low-density coordinate
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
open Real Color
variable [Fintype J] [DecidableEq J] [Fintype U] [Fintype V]
variable [DecidableEq U] [DecidableEq V] [Fintype X] [Fintype Y]


def Finish (J : Type) [Fintype J] [DecidableEq J] (t : State) (L δ r P : ℝ) :=
  ∃ (U X : Type) (_ : Fintype U) (_ : DecidableEq U) (_ : Nonempty U) (_ : Fintype X)
    (M : Stage J U X),
    M.Finishes ∧ M.cost t ≤ P/(Fintype.card J*L)*slice J U ∧
    (Fintype.card U:ℝ) ≤ exp (δ*L) ∧
    (M.book.card:ℝ) ≤ Fintype.card U * exp (r*L)

variable {t z : State} {P Q α σ : ℝ}

theorem ending [Nonempty V] (h : Accepts J t z L (δ/2) α P)
    (N : Stage J V Y) (hf : N.Finishes)
    (hn : N.cost z ≤ Q/(Fintype.card J*L)*slice J V)
    (hv : (Fintype.card V:ℝ) ≤ exp (δ/2*L))
    (hb : (N.book.card:ℝ) ≤ Fintype.card V * exp (β*L))
    (he : exp (α*L) + exp (β*L) ≤ exp (σ*L)) : Finish J t L δ σ (P+Q) := by
  obtain ⟨U,X,fu,du,hu,fx,M,hM,hm,hd⟩ := h
  refine ⟨U × V,_,inferInstance,inferInstance,inferInstance,inferInstance,M.chain N,
    M.finished N hf,?_,?_,?_⟩
  · apply (M.chain_bill N hM).trans
    refine le_trans (add_le_add
      (mul_le_mul_of_nonneg_left hM.2 (by unfold slice; positivity))
      (mul_le_mul_of_nonneg_left hn (by unfold slice; positivity))) ?_
    rw [show slice J (U × V) = slice J U*slice J V by simp [slice,mul_pow],add_div]
    exact le_of_eq (by ring)
  · rw [Fintype.card_prod,Nat.cast_mul]
    apply (mul_le_mul hm hv (Nat.cast_nonneg _) (exp_pos _).le).trans
    rw [←exp_add,show δ/2*L+δ/2*L = δ*L by ring]
  change (↑(joinBook M.book N.book).card:ℝ) ≤ _
  refine (Nat.cast_le.mpr (joinBook_card _ _)).trans ?_
  rw [Fintype.card_prod,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)))
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity))
  exact le_of_eq (by ring)

theorem finish_line (i : J) (h : Accepts J t z L (δ/2) α P)
    (ht : z.p * exp 1 ≤ p^2/2) (hp : 0 < p) (ho : p ≤ 1) (hn : 1 ≤ n)
    (hd : exp (-(p^2/2)*n) * n ≤ 1)
    (hc : 2/(n:ℝ) ≤ Q/(Fintype.card J*L))
    (hn' : (n:ℝ) ≤ exp (δ/2*L)) (hb : exp (2*p*n) + n ≤ exp (β*L))
    (he : exp (α*L) + exp (β*L) ≤ exp (σ*L)) : Finish J t L δ σ (P+Q) := by
  have : NeZero n := ⟨by omega⟩
  refine ending h (sweep (U:=Fin n) i (p^2)) (swept i (p^2)) ?_ ?_ ?_ he
  · refine (sweep_cost i ht (by simpa using hd)).trans (mul_le_mul_of_nonneg_right ?_
      (by unfold slice; positivity))
    simpa
  · simpa
  refine (sweep_book hp ho).trans ?_
  rw [Fintype.card_fin]
  exact hb.trans (le_mul_of_one_le_left (exp_pos _).le (by exact_mod_cast hn))

end
end Typical.Boxes
