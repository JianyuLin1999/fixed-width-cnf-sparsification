import ChainTotal

/-!
# A uniform factor six in the sampling intensity
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Shadow
variable {X Z : Finset V} {L : Finset V → Finset V → Prop}
variable {u z : Finset V × Finset V}

theorem log_five : Real.log 5 ≤ 41/25 := by
  rw [show (5:ℝ) = 2*2*(5/4) by norm_num,Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_lt_d9,Real.log_le_sub_one_of_pos (by norm_num : 0 < (5:ℝ)/4)]

theorem five : chance (Real.log 5) = 4/5 := by
  rw [chance,Real.exp_neg,Real.exp_log (by norm_num)]
  norm_num

theorem chain_short (h : ChainOnEdges H) (hh : Based H W)
    (hq : 0 < q) (hp : 6*q ≤ p) (ha : 0 < a)
    (hc : 12*p/35 ≤ chance a) (ht : a + 5*p/8 ≤ t) :
    ∃ G, Covers G H ∧ p * bill q G ≤ 4 * q * loss (odds t) H W := by
  have hp₀ : 0 < p := lt_of_lt_of_le (by positivity) hp
  have he : Real.log 5 * q ≤ chance a * chance (Real.log 5) := by
    rw [five]
    linarith [mul_le_mul_of_nonneg_right log_five hq.le]
  obtain ⟨G,hg,hc⟩ := chain_price h hh ha (Real.log_nonneg (by norm_num)) hq he
    (show a < t by linarith)
  rw [five] at hc
  refine ⟨G,hg,?_⟩
  linarith [mul_le_mul_of_nonneg_right ht (bill_pos hq.le G),
    mul_nonneg hq.le (loss_positive_base hh ha.le)]

theorem chain_small (h : ChainOnEdges H) (hh : Based H W)
    (hq : 0 < q) (hp : 6*q ≤ p) (hu : p ≤ 1/4) :
    ∃ G, Covers G H ∧ p * bill q G ≤ 4 * q * loss (odds p) H W := by
  have hp₀ : 0 < p := lt_of_lt_of_le (by positivity) hp
  apply chain_short h hh hq hp (show 0 < 3*p/8 by positivity) _ (by linarith)
  apply le_trans _ (chance_lower (by positivity))
  rw [le_div_iff₀ (by positivity)]
  nlinarith

theorem compare_at (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : 0 ≤ t) (hc : chance t ≤ p)
    (W : Finset V) {f : Finset V → ℝ} (hf : Antitone f) :
    coin W p f ≤ law W t f := by
  induction W using Finset.induction_on generalizing f with
  | empty => simp [coin,law,op]
  | @insert v W hv ih =>
    let g := fun X : Finset V => f (insert v X)
    have hg : Antitone g := fun _ _ hs => hf (insert_subset_insert v hs)
    have hh := law_mono (W:=W) (f:=g) (g:=f) ht (fun X _ => hf (subset_insert v X))
    rw [coin_insert hv,law_insert hv]
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih hf) (sub_nonneg.mpr hp'))
      (mul_le_mul_of_nonneg_left (ih hg) hp)).trans ?_
    dsimp only [g] at *
    linarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hh)]

end Shadow

end
end Flagship.Containers.Routing
