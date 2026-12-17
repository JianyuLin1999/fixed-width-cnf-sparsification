import HalfSandwich

/-!
# A scalar threshold for paying for the sampled transversals
-/
namespace Flagship.Containers.Routing.Half
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S : Finset V}
variable {q p K x y t a s δ : ℝ} {m k n r : ℕ}


open Real

/-- The feasible reciprocal prices, with zero adjoined. -/
def affordable (m r : ℕ) : Set ℝ :=
  {x | x = 0 ∨ (0 < x ∧ 1 ≤ mean m ({univ} : Graph (Fin r)) (1/x))}

def capacity (m r : ℕ) := sSup (affordable m r)

theorem affordable_ne (m r : ℕ) : (affordable m r).Nonempty :=
  ⟨0,Or.inl rfl⟩

theorem upper (hm : 0 < m) (hr : 0 < r) (ht : 0 < t) :
    ∀ x ∈ affordable m r, x ≤ relaxed m r t := by
  let : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  intro x hx
  rcases hx with h|⟨hx,h⟩
  · have hs : 0 ≤ slack m t := by
      unfold slack
      linarith [mul_le_mul_of_nonneg_left (tanh_lt_one t).le (Nat.cast_nonneg (α:=ℝ) m)]
    have hp : 0 < tanh t := by
      rw [tanh_eq_sinh_div_cosh]
      exact div_pos (sinh_pos_iff.mpr ht) (cosh_pos t)
    rw [h,relaxed]
    unfold penalty
    positivity
  have hl := (price_sandwich (V:=Fin r) hm (by positivity : 0 ≤ 1/x) ht).2.2 h
  rw [Fintype.card_fin,one_div,inv_mul_eq_div,one_le_div hx] at hl
  exact hl

theorem price_upper (hm : 0 < m) (hr : 0 < r) (ht : 0 < t) :
    capacity m r ≤ relaxed m r t :=
  csSup_le (affordable_ne _ _) (upper hm hr ht)

theorem allowed (hm : 0 < m) (hr : 0 < r) (hy : 0 < y)
    (h : 1 ≤ mean m ({univ} : Graph (Fin r)) y) :
    1/y ≤ capacity m r := by
  refine le_csSup ⟨relaxed m r 1,upper hm hr (by norm_num)⟩ (Or.inr ⟨by positivity,?_⟩)
  simpa only [one_div,inv_inv] using h

theorem budget_lower (hm : 0 < m) (hr : 0 < r)
    (h : 0 < x → 1 ≤ mean m ({univ} : Graph (Fin r)) (1/x)) :
    x ≤ capacity m r := by
  refine le_csSup_of_le (b:=max x 0) ⟨relaxed m r 1,upper hm hr (by norm_num)⟩ ?_ ?_
  · rcases le_or_gt x 0 with hx|hx
    · exact Or.inl (max_eq_right hx)
    rw [max_eq_left hx.le]
    exact Or.inr ⟨hx,h hx⟩
  · exact le_max_left _ _

theorem price_lower (hm : 0 < m) (hr : 0 < r) (ht : 0 < t) :
    strict m r t ≤ capacity m r := by
  let : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  refine budget_lower hm hr fun hp => ?_
  exact (price_sandwich (V:=Fin r) hm (by positivity : 0 ≤ 1/strict m r t) ht).2.1
    (by rw [Fintype.card_fin,div_mul_cancel₀ _ hp.ne'])

end
end Flagship.Containers.Routing.Half
