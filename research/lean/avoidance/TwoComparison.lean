import TwoReserve

/-!
# A two-intensity bound with an additive loss
-/
namespace Flagship.Containers.Routing.DualTime
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R D : ℝ} {m k n r i h s l j d : ℕ} {v : V}

theorem ratio (ht : 0 < t) (ht' : t ≤ 1) :
    chance t ≤ Real.exp 3 * chance (t/8) := by
  have h₀ : chance t ≤ t := by unfold chance;linarith [Real.add_one_le_exp (-t)]
  have h₁ := chance_half (show 0 ≤ t/8 by positivity) (by linarith)
  have h₂ : 16 ≤ Real.exp 3 := by
    have he : 2.6 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [show (3:ℝ)=(↑(3:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
    exact (by norm_num : (16:ℝ) ≤ 2.6^3).trans (pow_le_pow_left₀ (by norm_num) he _)
  exact (show chance t ≤ 16*chance (t/8) by linarith).trans
    (mul_le_mul_of_nonneg_right h₂ (chance_nn (by positivity)))

theorem actual (hq : 0 < q) (ht : 0 < t) (ht' : t ≤ 1) (hu : 16*q ≤ t)
    (hr : ranked H W (2^h)) (hM : 0 ≤ M) (hm : M ≤ 2^l)
    (hd : Real.exp (-x)*law W (t/8) (okay H) < law W t (okay H))
    (hx : x + 1536*q*W.card*steps l h ≤ 7*t*M/(32*q)) :
    ∃ G, Covers G H ∧ bill q G ≤ 3/4*M := by
  have he : t/8+7*t/8=t := by ring
  have hz : 0 < diff H W (t/8) (7*t/8) x := by rw [diff,he];exact sub_pos.mpr hd
  obtain ⟨K,hK,hl,_,hn⟩ := prune (by positivity) (by positivity)
    (z:=3) (by rw [he];exact ratio ht ht') hz
  let b := 8*q*x/(7*t)
  let c := 24*q/(7*t)
  have hc : 0 ≤ c := by unfold c;positivity
  have hc' : 4*c ≤ 1 := by
    unfold c
    rw [mul_div_assoc',div_le_iff₀ (by positivity)]
    linarith
  have hs : Sparse K W b c q := by
    intro X hw hh
    unfold b c
    rw [div_mul_eq_mul_div,←add_div,le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (hn _ hw hh) hq.le]
  refine affine hq hM hm hc hc' hs hl hr hK ?_
  unfold b c
  rw [le_div_iff₀ (by positivity)] at hx
  rw [div_mul_eq_mul_div,←add_div,div_le_iff₀ (by positivity)]
  linarith

theorem comparison (hq : 0 < q) (ht : 0 < t) (ht' : t ≤ 1) (hu : 16*q ≤ t)
    (hr : ranked H W (2^h)) (hM : 0 ≤ M) (hm : M ≤ 2^l)
    (hd : ∀ G, Covers G H → 3/4*M < bill q G) :
    law W t (okay H) ≤
      Real.exp (1536*q*W.card*steps l h - 7*t*M/(32*q)) * law W (t/8) (okay H) := by
  by_contra! hj
  rw [←neg_sub] at hj
  obtain ⟨G,hG,hg⟩ := actual hq ht ht' hu hr hM hm hj (by linarith)
  exact (hd G hG).not_ge hg

end
end Flagship.Containers.Routing.DualTime
