import BoxDial

/-!
# Asymptotic round budgets and their closure under concatenation
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
open Real Color
variable [Fintype J] [DecidableEq J] [Fintype U] [Fintype V]


def Accepts (J : Type) [Fintype J] [DecidableEq J] (t z : State) (L δ r P : ℝ) :=
  ∃ (U X : Type) (_ : Fintype U) (_ : DecidableEq U) (_ : Nonempty U) (_ : Fintype X)
    (M : Stage J U X),
    M.Runs t z (P/(Fintype.card J*L)) ∧
    (Fintype.card U:ℝ) ≤ exp (δ*L) ∧
    (M.book.card:ℝ) ≤ Fintype.card U * exp (r*L)

def Achievable (J : Type) [Fintype J] [DecidableEq J] (t z : State) (P : ℝ) :=
  ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ δ : ℝ, 0 < δ →
    ∀ᶠ L : ℝ in atTop, Accepts J t z L δ r P

variable {t z w : State} {P Q α σ : ℝ}

theorem Accepts.combine (h : Accepts J t z L (δ/2) α P) (h' : Accepts J z w L (δ/2) β Q)
    (he : exp (α*L) + exp (β*L) ≤ exp (σ*L)) : Accepts J t w L δ σ (P+Q) := by
  obtain ⟨U,X,fu,du,hu,fx,M,hM,hm,hb⟩ := h
  obtain ⟨V,Y,fv,dv,hv,fy,N,hN,hn,hc⟩ := h'
  refine ⟨U × V,_,inferInstance,inferInstance,inferInstance,inferInstance,M.chain N,?_,?_,?_⟩
  · rw [add_div]
    exact M.compose N hM hN
  · rw [Fintype.card_prod,Nat.cast_mul]
    apply (mul_le_mul hm hn (Nat.cast_nonneg _) (exp_pos _).le).trans
    rw [←exp_add,show δ/2*L+δ/2*L = δ*L by ring]
  change (↑(joinBook M.book N.book).card:ℝ) ≤ _
  refine (Nat.cast_le.mpr (joinBook_card _ _)).trans ?_
  rw [Fintype.card_prod,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)))
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity))
  exact le_of_eq (by ring)

theorem Achievable.plus (h : Achievable J t z P) (h' : Achievable J z w Q) :
    Achievable J t w (P+Q) := by
  obtain ⟨α,ha,ha',h⟩ := h
  obtain ⟨β,_,hb',h'⟩ := h'
  obtain ⟨σ,hs,hs'⟩ := exists_between (max_lt ha' hb')
  refine ⟨σ,ha.trans ((le_max_left _ _).trans_lt hs),hs',?_⟩
  intro δ hδ
  filter_upwards [h _ (half_pos hδ),h' _ (half_pos hδ),
    dominate 0 (lt_of_le_of_lt (le_max_left _ _) hs) 2,
    dominate 0 (lt_of_le_of_lt (le_max_right _ _) hs) 2] with L hL hL' ha₁ hb₁
  refine hL.combine hL' ?_
  simp only [pow_zero,mul_one] at ha₁ hb₁
  linarith

theorem Achievable.more (h : Achievable J t z P) (he : P ≤ Q) :
    Achievable J t z Q := by
  obtain ⟨α,hα,hα',h⟩ := h
  refine ⟨α,hα,hα',fun δ hd => ?_⟩
  filter_upwards [h _ hd,eventually_gt_atTop (0:ℝ)] with L hL hl
  obtain ⟨U,X,fu,du,hu,fx,M,hM,hm,hb⟩ := hL
  exact ⟨U,X,fu,du,hu,fx,M,M.monotone hM
    (div_le_div_of_nonneg_right he (by positivity)),hm,hb⟩

end
end Typical.Boxes
