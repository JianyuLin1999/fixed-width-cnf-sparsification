import KAttained
import KScalePiece

/-! Interpolated single-output and exact-cover lower bounds on actual Boolean
assignments for arbitrary sufficiently large real budgets. -/
namespace ExactWidth.Hard
open Finset Filter Phase3.StandardModel Phase9.MainBound Phase9.LocalBarrier
open FixedWidthKernel.Scale
open scoped Classical

/-- One fixed block witnesses all repetition counts without auxiliary variables.
The residual consists of the actual original-coordinate Boolean assignments. -/
def RealBlock (k u : ℕ) (c C : ℝ) : Prop :=
  ∃ R H : Finset (Finset (V k u)), R ⊆ level (k*u) ∧ R.Nonempty ∧
    (k-1)*draws k u ≤ k*R.card ∧ R.card≤draws k u ∧
    (∀ e∈H,e.card=k) ∧ (∀ v,∃ e∈H,v∈e) ∧
    (∀ Z∈R,∀ e∈H,¬e⊆Z) ∧ (height k u).choose k ≤ 2*H.card ∧
    ∀ t : ℕ, (∀ z∈Prefix.assignments t R, models (input t H) z) ∧
      (∀ G : Formula (Fin t × V k u),
        (G.card:ℝ) ≤ C*((t*height k u:ℕ):ℝ) →
        (∀ D∈G,D.card≤k) → (∀ z,models G z → models (input t H) z) →
        (((Prefix.assignments t R).filter (models G)).card:ℝ)/((Prefix.assignments t R).card:ℝ) ≤
          Real.exp (-(c*((t*height k u:ℕ):ℝ)*Real.log C / C^(1/((k-1:ℕ):ℝ))))) ∧
      (∀ m (Gs : Fin m → Formula (Fin t × V k u)),
        (∀ i,((Gs i).card:ℝ)≤C*((t*height k u:ℕ):ℝ)) →
        (∀ i,∀ D∈Gs i,D.card≤k) →
        (∀ z, models (input t H) z ↔ ∃ i, models (Gs i) z) →
        Real.exp (c*((t*height k u:ℕ):ℝ)*Real.log C / C^(1/((k-1:ℕ):ℝ))) ≤ m)

private theorem integer_budget {n X D : ℕ} {C : ℝ} (cap : C≤(D:ℝ))
    (size : (X:ℝ)≤C*n) : X≤n*D := by
  have : (X:ℝ)≤(D:ℝ)*n :=
    size.trans (mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg _))
  rw [mul_comm]
  exact_mod_cast this

/-- For every fixed width, one strictly positive constant works for every
large real density. The integer cutoff M may be prescribed independently. -/
theorem all_real_piece (k : ℕ) (hk : 2≤k) :
    ∃ c : ℝ, 0<c ∧ ∀ M : ℕ, ∀ᶠ C : ℝ in atTop,
      ∃ u : ℕ, M≤u ∧ RealBlock k u c C := by
  obtain ⟨m,hard⟩:=eventually_atTop.mp (eventually_hard k hk)
  obtain ⟨c,c0,interp⟩:=fraction_interpolation k hk
  refine ⟨c,c0,?_⟩
  intro M
  filter_upwards [interp (max M m)] with C pick
  obtain ⟨u,um,budgetC,scale⟩:=pick
  obtain ⟨R,H,lev,non,lo,hi,edges,occ,safe,dens,piece⟩:=hard u (by omega)
  refine ⟨u,by omega,R,H,lev,non,lo,hi,edges,occ,safe,dens,?_⟩
  intro t
  obtain ⟨good,one,cover⟩:=piece t
  let r := c*((t*height k u:ℕ):ℝ)*Real.log C / C^(1/((k-1:ℕ):ℝ))
  have limit : (fraction k u)^((t:ℝ)/(24*k)) ≤ Real.exp (-r) := by
    simpa only [fraction,r,Nat.cast_mul] using scale t
  refine ⟨good,?_,?_⟩
  · intro G size wid sound
    have pieceG:=one G (integer_budget budgetC size) wid sound
    have pos : 0<((Prefix.assignments t R).card:ℝ) := by
      rw [Prefix.assignments_card,Nat.cast_pow]
      exact pow_pos (by exact_mod_cast card_pos.mpr non) _
    apply (div_le_iff₀ pos).mpr
    exact pieceG.trans (by simpa only [mul_comm] using
      (mul_le_mul_of_nonneg_left limit pos.le))
  · intro m Gs size wid cov
    have counted:=cover m Gs (fun i=> integer_budget budgetC (size i)) wid cov
    have h := counted.trans (mul_le_mul_of_nonneg_left limit (Nat.cast_nonneg m))
    rw [Real.exp_neg,←div_eq_mul_inv] at h
    change Real.exp r ≤ (m:ℝ)
    simpa only [one_mul] using (le_div_iff₀ (Real.exp_pos r)).mp h

end ExactWidth.Hard
