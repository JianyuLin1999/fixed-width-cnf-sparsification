import BarrierTruncation

/-!
# Uniform failures of the clipped average at any fixed jump
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}
variable {i₀ j₀ e₀ : ℕ} {f g h₀ : Finset V → ℝ} {x₀ y₀ A₀ B₀ D₀ L₀ v₀ : ℝ}

/-- All parameters of the jump can be fixed before choosing W. The
    all-singletons price can be forced with high probability. -/
theorem repeated (hs : s+2 ≤ k) (hp : 0 < p) (ht : 3*p/4 ≤ t) (ht' : t ≤ p)
    (hu : p ≤ 1) (hq : 0 < q) (ha : q ≤ a) (ha' : 4*a ≤ p)
    (hc : 16 ≤ c) (m : ℕ) :
    ∃ (H : Graph ℕ) (W : Finset ℕ), m < W.card ∧ ranked H W k ∧
      Heavy q (7/8*(q*W.card)) H ∧ coin W p (okay H) ≤ Real.exp (-(W.card*p)/4) ∧
      0 < norm H W a t p ∧
      light H W a t p q s (q*W.card) ≤ Real.exp (-c)*norm H W a t p ∧
      ∀ M ≥ 2*q*W.card, ∀ G, Covers G H →
        (q/p)*law W a (fun X => score H W t p X * debt H W t p X) <
          law W a (fun X => score H W t p X * min (bill q G) (charge H W X t p M q s)) := by
  obtain ⟨n,z,hn,hz,he,hw,hgap⟩ := large_parameters (c:=c) hs hq ha m
  have hc' : 1 ≤ c := by linarith
  have ht₀ : 0 ≤ t := by linarith
  have ha₀ := (hq.trans_le ha).le
  obtain ⟨H,W,R,x,hr,hx,h⟩ :=
    high_probability hs hp ht ht' hu hq ha ha' hz he hw hc' hgap
  have h₁ := (copies_bound hc' (by linarith : 1 ≤ z) k s).1
  have h₂ := hn.trans_le (Nat.le_mul_of_pos_left n h₁)
  refine ⟨H,W,h₂.trans_le h.small,h.rank,h.heavy,h.easy,h.pos,?_,
    fun M hM G hG => h.strict (hc.trans hx) hr (Nat.zero_le m |>.trans_lt h₂)
      hp ht₀ ht' ha₀ hq hM hG⟩
  apply le_trans _ (h.rare.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg hx)) h.pos.le))
  apply law_mono ha₀
  intro X _
  unfold quiet
  split
  next he' => rw [if_pos (he'.trans_le hr)]
  · exact quiet_nn ht₀ hp.le ..

end
end Flagship.Containers.Routing.RatioBound.Barrier
