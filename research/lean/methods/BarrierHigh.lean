import BarrierAmplify

/-!
# Failure persists after capping at the global optimum
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}
variable {i₀ j₀ e₀ : ℕ} {f g h₀ : Finset V → ℝ} {x₀ y₀ A₀ B₀ D₀ L₀ v₀ : ℝ}

theorem high_probability (hs : s+2 ≤ k) (hp : 0 < p) (ht : 3*p/4 ≤ t) (ht' : t ≤ p)
    (hu : p ≤ 1) (hq : 0 < q) (ha : q ≤ a) (ha' : 4*a ≤ p)
    (hz : 64 ≤ z) (hn : a*n = z^2*k) (hw : 16*k ≤ q*n)
    (hc : 1 ≤ c) (hgap : (c+1)*(8192*(a/q))^k ≤ z^(k-1-s)) :
    ∃ (H : Graph ℕ) (W : Finset ℕ) (R x : ℝ), q*W.card ≤ R ∧ c ≤ x ∧
      Witness H W k s (copies k s z c*n) a t p q R x := by
  let j := copies k s z c
  let b := a/q
  let r := q*(2*(j*n:ℕ):ℝ)
  have hb : 0 < b := div_pos (hq.trans_le ha) hq
  have g : Regime k s n a t p q b z r :=
    ⟨hs,hp,ht,ht',hu,hq,ha,ha',hz,hn,hw,hb,(div_mul_cancel₀ _ hq.ne').ge,
      enough_copies hc hz hs hb hq ha hn hgap⟩
  obtain ⟨hj,hx,_⟩ := copies_bound hc (by linarith : 1 ≤ z) k s
  obtain ⟨H,W,h⟩ := g.many hj
  exact ⟨H,W,r,_,mul_le_mul_of_nonneg_left (by exact_mod_cast h.upper) hq.le,hx,h⟩

theorem low_prob (hx : 16 ≤ x) : Real.exp (-x) ≤ 1/16 := by
  rw [Real.exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp x])

omit [DecidableEq V] in
theorem law_minus (W : Finset V) (a : ℝ) (f g : Finset V → ℝ) :
    law W a (fun X => f X - g X) = law W a f - law W a g := by
  simp only [law,op,mul_sub,sum_sub_distrib,sub_div]

theorem Witness.truncated (g : Witness H W k s n a t p q R x)
    (hx : 16 ≤ x) (hr : q*W.card ≤ R)
    (hp : 0 < p) (ht : 0 ≤ t) (ht' : t ≤ p) (ha : 0 ≤ a) (hq : 0 < q)
    (hM : 2*q*W.card ≤ M) (hb : 7/8*(q*W.card) ≤ b) :
    (13/16)*(q*W.card)*norm H W a t p ≤
      law W a (fun X => score H W t p X * min b (charge H W X t p M q s)) := by
  have hv : light H W a t p q s R ≤ (1/16)*norm H W a t p :=
    g.rare.trans (mul_le_mul_of_nonneg_right (low_prob hx) g.pos.le)
  have hv' : 0 ≤ q*W.card := by positivity
  calc
    _ ≤ 7/8*(q*W.card)*(norm H W a t p - light H W a t p q s R) := by
      linarith [mul_le_mul_of_nonneg_left hv hv',mul_nonneg hv' g.pos.le]
    _ ≤ _ := by
      rw [norm,light,←law_minus,←law_left]
      apply law_mono ha
      intro X _
      have hn : 0 ≤ score H W t p X := val_nn ht (by positivity) ..
      rw [plain hp ht' hq hM]
      unfold quiet
      split
      · rw [sub_self,mul_zero]
        apply mul_nonneg hn
        apply le_min (by linarith)
        rw [bill_sum]
        exact sum_nonneg (fun _ _ => by positivity)
      next he =>
        rw [sub_zero,mul_comm]
        exact mul_le_mul_of_nonneg_left
          (le_min hb ((by linarith : 7/8*(q*W.card) ≤ R).trans (not_lt.mp he))) hn

end
end Flagship.Containers.Routing.RatioBound.Barrier
