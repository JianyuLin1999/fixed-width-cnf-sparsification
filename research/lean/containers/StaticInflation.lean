import ThinnedPressure

/-!
# A pressure comparison with an adjustable loss factor
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {J : V → Graph V} {h₀ : ℝ} {c : ℝ}

theorem nonnegative_edits (H : Graph V) (W : Finset V) (ht : 0 ≤ t) :
    0 ≤ law W t (edits H) := by
  rw [←law_const W t 0]
  apply law_mono ht
  intro X _
  unfold edits
  positivity

theorem pressure_inflation (h : Static H W J b) (hb : 0 ≤ b)
    (hr : Based H W) (ha : 0 < a) (ht : a ≤ t)
    (hd : b * chance a ≤ d * chance t) :
    chance t * pressure W a J ≤ (1+d) * law W t (edits H) := by
  have hp := chance_pos ha
  have ht' := ha.trans_le ht
  have hn := chance_pos ht'
  have hK := nonnegative_edits H W ht'.le
  rcases ht.eq_or_lt with rfl|h'
  · have hm : b ≤ d := le_of_mul_le_mul_right hd hp
    rw [←pressure_cost a h.1]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (show b ≤ 1+d by linarith) hK)
    rw [←law_scale]
    exact law_mono ha.le (fun _ hx => h.2 _ hx)
  have he : chance a < chance t :=
    sub_lt_sub_left (Real.exp_lt_exp.mpr (neg_lt_neg h')) 1
  obtain ⟨c,hc,hc'⟩ := pick_retention (div_pos hp hn).le ((div_lt_one hn).mpr he)
  have he' : chance a = chance t * chance c := by rw [hc', mul_div_cancel₀ _ hn.ne']
  have hc₀ : 0 < chance c := by rw [hc']; exact div_pos hp hn
  have hu : b * chance c ≤ d := by
    rw [hc',←mul_div_assoc]
    exact (div_le_iff₀ hn).mpr hd
  have hh := static_thinning h hb hr ht'.le hc he'
  rw [pressure_cost a h.1,he',mul_comm (chance t),mul_assoc] at hh
  exact (le_of_mul_le_mul_left hh hc₀).trans (mul_le_mul_of_nonneg_right (by linarith) hK)



end
end Flagship.Containers.Routing
