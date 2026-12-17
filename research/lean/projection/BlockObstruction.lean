import ProbeGap

/-!
# The near-unit leading coefficient for every product of two eligible blocks
-/
namespace Robust
open Finset
open scoped Classical
noncomputable section
variable {ρ t w x y : ℝ} {D : ℕ}

variable {I L R A B : Type} [Fintype I] [Nonempty I] [Fintype L] [Fintype R]
    [Nonempty L] [Nonempty R] {P : Side A L} {Q : Side B R}

theorem change_dec {T : Type} (a b : DecidableEq T) (dict : Finset (Finset T))
    (M : ℕ) (δ : ℝ) (S : Finset T) :
    @Typical.represents T a dict M δ S ↔ @Typical.represents T b dict M δ S := by
  rw [Subsingleton.elim a b]

theorem obstruct_blocks (h : Regime ρ (size I) w (size L) (size R) D)
    (hp : P.Block w (blockRate w)) (hq : Q.Block w (blockRate w))
    (dict : Finset (Finset ((I → A) × (I → B))))
    (hc : (dict.card:ℝ) ≤ Real.exp (capacity ρ (size I) (size L) (size R))) :
    ∃ H : Matrix (I × L) (I × R), (pairs (P.product I) (Q.product I) H).Nonempty ∧
      ∀ (M : ℕ) (δ : ℝ), 2*M*cut ρ (size I) w < 1-δ → 2*M*cut ρ (size I) w ≤ 1 →
        ¬Typical.represents dict M δ (pairs (P.product I) (Q.product I) H) := by
  let u := optionTest ρ (size I) w (size L) (size R) D (Fintype.card L) (Fintype.card R)
  have hv : Valid u (I × L) (I × R) :=
    h.test (size_prod _ _) (size_prod _ _) rfl rfl
  have hl : Local (P.product I) (Q.product I) (size I)⁻¹ (size I*w)
      (surcharge (size I) w) (Real.exp (-(ρ/4)*(size I*w))) u :=
    local_of_blocks (I:=I) (u:=u) hp hq h.slots.le h.low_exp rfl h.small_beta
  obtain ⟨H,hn,hh⟩ := obstruction hl hv (inv_nonneg.mpr (size_nn _)) h.pos.le h.nonneg
    (h.failure (size_prod _ _) (size_prod _ _)) dict (h.gap hc)
  exact ⟨H,hn,fun M δ hs he hrep => hh M δ hs he ((change_dec _ _ _ _ _ _).mp hrep)⟩

theorem obstruct_few (h : Regime ρ (size I) w (size L) (size R) D)
    (hp : P.Block w (blockRate w)) (hq : Q.Block w (blockRate w))
    (dict : Finset (Finset ((I → A) × (I → B))))
    (hc : (dict.card:ℝ) ≤ Real.exp (capacity ρ (size I) (size L) (size R))) :
    ∃ H : Matrix (I × L) (I × R), (pairs (P.product I) (Q.product I) H).Nonempty ∧
      ∀ (M : ℕ) (δ : ℝ), (M:ℝ) ≤ Real.exp (ρ/64*(size I*w)) →
        0 ≤ δ → 2*Real.exp (-(ρ/64)*(size I*w)) < 1-δ →
        ¬Typical.represents dict M δ (pairs (P.product I) (Q.product I) H) := by
  obtain ⟨H,hn,hh⟩ := obstruct_blocks h hp hq dict hc
  refine ⟨H,hn,?_⟩
  intro M δ hm hd he
  have h₁ : 2*M*cut ρ (size I) w < 1-δ := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm
      (by norm_num : (0:ℝ) ≤ 2)) (Real.exp_pos _).le) ?_
    rw [cut,mul_assoc,← Real.exp_add,show ρ/64*(size I*w) + -(ρ/32)*(size I*w) =
      -(ρ/64)*(size I*w) by ring]
    exact he
  exact hh M δ h₁ (by linarith only [h₁,hd])

end
end Robust
