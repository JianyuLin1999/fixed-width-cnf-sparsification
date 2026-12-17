import WordRainbow

/-!
# Avoidance and integral cost from a bound on all legal sizes
-/
namespace Flagship.Containers.Routing.Sprinkle.Words
open Finset Function Filter Fragments
open scoped Classical Topology
noncomputable section
variable {ι J V : Type} [Fintype ι] [Fintype J] [Fintype V]
variable {r m k n : ℕ} {t s p c q δ a b ε : ℝ}

variable [DecidableEq V] {H : Graph V} {W : Finset V}

def thin (a : ℝ) (X : Finset V) := mark ((X.card:ℝ) ≤ a)

omit [Fintype V] [DecidableEq V] in
theorem tilt_small (W : Finset V) (ht : 0 ≤ t) (hs : 0 ≤ s) (hb : 0 ≤ b)
    (hc : odds t ≤ Real.exp b * odds s) (a : ℝ) :
    law W t (thin a) ≤ Real.exp ((s-t)*W.card + b*a) := by
  have h₁ : op W (odds t) (thin a) ≤ Real.exp (b*a) * op W (odds s) (fun _ => 1) := by
    unfold op
    rw [mul_sum]
    apply sum_le_sum
    intro X _
    by_cases hX : (X.card:ℝ) ≤ a
    · simp only [thin,mark,if_pos hX,mul_one]
      apply le_trans (pow_le_pow_left₀ (odds_nonneg ht) hc X.card)
      rw [mul_pow,← Real.exp_nat_mul,mul_comm (X.card:ℝ)]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hX hb)) (pow_nonneg (odds_nonneg hs) _)
    · simp only [thin,mark,if_neg hX,mul_zero,mul_one]
      exact mul_nonneg (Real.exp_pos _).le (pow_nonneg (odds_nonneg hs) _)
  have hm := law_const W s 1
  unfold law at hm ⊢
  rw [div_eq_iff (by positivity),one_mul] at hm
  rw [hm] at h₁
  rw [div_le_iff₀ (by positivity)]
  refine h₁.trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

omit [Fintype V] in
theorem thin_loss (hb : Based H W) (ht : 0 ≤ t) (hs : 0 ≤ s) (hd : 0 ≤ b)
    (hc : odds t ≤ Real.exp b * odds s)
    (hh : ∀ X ⊆ W, Legal H X → (X.card:ℝ) ≤ a) :
    (t-s)*W.card - b*a ≤ D H W t ∅ := by
  have hl : Legal H ∅ := fun E he h => (hb E he).1.ne_empty (subset_empty.mp h)
  have hy := Z_pos ht hl W
  have he : Z H W t ∅ ≤ Real.exp ((s-t)*W.card+b*a) := by
    rw [start]
    refine le_trans ?_ (tilt_small W ht hs hd hc a)
    apply law_mono ht
    intro X hx
    by_cases h : Legal H X
    · simp [okay,h,thin,mark,hh X hx h]
    · simpa [okay,h,thin] using mark_nonneg ((X.card:ℝ) ≤ a)
  have hr := Real.log_le_log hy he
  rw [Real.log_exp] at hr
  unfold D
  linarith

omit [Fintype V] in
theorem thin_cost (hb : Based H W) (hq : 0 < q) (hq' : q < 1)
    (hh : ∀ X, Legal H X → (X.card:ℝ) ≤ a) :
    Heavy q (q*W.card-a) H := by
  let t := - Real.log (1-q)
  have ht : 0 ≤ t := neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))
  have he : chance t = q := by
    rw [chance,show -t = Real.log (1-q) by simp [t], Real.exp_log (by linarith)]
    ring
  intro G hg
  have hh₁ : law W t (fun X => (X.card:ℝ) - a) ≤ law W t (edits H) := by
    apply law_mono ht
    intro X _
    obtain ⟨I,hi,hi'⟩ := clean_exists hb X
    have h₁ : X.card ≤ clean H X + I.card := by
      have hi₂ : (X ∩ I).card ≤ I.card := card_le_card inter_subset_right
      have := card_sdiff_add_card_inter X I
      omega
    unfold edits
    linarith [show (X.card:ℝ) ≤ clean H X + (I.card:ℝ) by exact_mod_cast h₁, hh I hi]
  have hc := law_sdiff_card W ∅ t
  simp only [sdiff_empty,he] at hc
  rw [law_sub',law_const,hc] at hh₁
  obtain ⟨J,hj,hc'⟩ := orient_cover ht hb hg
  rw [he] at hc'
  exact hh₁.trans ((lower_charge ht hj).trans hc')

end
end Flagship.Containers.Routing.Sprinkle.Words
