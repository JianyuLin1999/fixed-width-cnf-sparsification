import WordTilt

/-!
# Consequences of a tight cap on legal sizes
-/
namespace Flagship.Containers.Routing.Sprinkle.Words
open Finset Function Filter Fragments
open scoped Classical Topology
noncomputable section
variable {ι J V : Type} [Fintype ι] [Fintype J] [Fintype V]
variable {r m k n : ℕ} {t s p c q δ a b ε : ℝ}

variable {H : Graph V} [DecidableEq V]

theorem pay_prob (hb : Based H univ) (hs : 0 < s) (hs' : s ≤ 1)
    (he : 0 < ε) (he' : ε ≤ 1) (ha : a ≤ s*ε^2/8)
    (hc : ∀ X, Legal H X → (X.card:ℝ) ≤ a * Fintype.card V) :
    (1-ε)*s*Fintype.card V ≤ D H univ s ∅ := by
  have hu : 1+2/ε ≤ 4/ε := by
    rw [← le_sub_iff_add_le,← sub_div,le_div_iff₀ he]
    linarith
  have h₁ : (1+2/ε)*a ≤ s*ε/2 := by
    apply le_trans (mul_le_mul_of_nonneg_left ha (show 0 ≤ 1+2/ε by positivity))
    apply le_trans (mul_le_mul_of_nonneg_right hu (show 0 ≤ s*ε^2/8 by positivity))
    apply le_of_eq
    field_simp
    ring
  have hl := odds_scale hs.le hs' (show 0 ≤ s*ε/2 by positivity)
    (b:=2/ε) (by field_simp; exact le_rfl)
  have hh := thin_loss hb hs.le (by positivity) (by positivity) hl (fun X _ => hc X)
  rw [card_univ] at hh
  linarith [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))]

theorem pay_cost (hb : Based H univ) (hq : 0 < q) (hq' : q < 1) (ha : a ≤ q*ε)
    (hc : ∀ X, Legal H X → (X.card:ℝ) ≤ a * Fintype.card V) :
    Heavy q ((1-ε)*q*Fintype.card V) H := by
  intro G hg
  have hh := thin_cost hb hq hq' hc G hg
  rw [card_univ] at hh
  linarith [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))]

end
end Flagship.Containers.Routing.Sprinkle.Words
