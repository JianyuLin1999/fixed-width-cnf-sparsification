import PeakWindow

/-!
# An integrated estimate for discounted covers
-/
namespace Flagship.Containers.Routing.Precision
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}
variable {γ ρ θ ξ η ζ μ σ : ℝ}

theorem integral_price (h : Late r t ζ) (hr : ranked H W i) (hi : i ≤ r)
    (hw : ∀ v, 0 < w v) (hg : Best H W w α G) (ha : α < 1) (hu : t/2 ≤ u)
    (hb : 0 ≤ B₀) (hc : (1+ζ^10/32-α)*B₀ ≤ adjusted W w α G) :
    survive H W w u ≤ Real.exp (-((u-t*ζ^10/32)*B₀)) := by
  have ht := h.tp
  have hz := h.pos
  have hw₀ (v) (_ : v ∈ W) := hw v
  let a := t*ζ^10/32
  have hp : 0 < a := by unfold a;positivity
  have hl : a < u := by
    unfold a
    linarith [mul_le_mul_of_nonneg_left (pow_le_one₀ (n:=10) hz.le h.unit) ht.le]
  have hd (x : ℝ) (hx : a ≤ x) := Profile.derivative hr.base (hp.trans_le hx) hw₀
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (Dloss H W w) (speed H W w) hl
    (fun y hy => (hd y hy.1).continuousAt.continuousWithinAt) (fun y hy => hd y hy.1.le)
  have hs : B₀ ≤ speed H W w x := by
    have hh : 0 < Real.exp ((i:ℝ)/x)-α := by
      have hp' : 0 < x := hp.trans hx.1
      linarith [Real.add_one_le_exp ((i:ℝ)/x),show 0 ≤ (i:ℝ)/x by positivity]
    apply le_of_mul_le_mul_left _ hh
    exact (mul_le_mul_of_nonneg_right (sub_le_sub (h.fast hi hx.1.le) le_rfl) hb).trans
      (hc.trans (best_speed hr hw hg (hp.trans hx.1)))
  rw [he,le_div_iff₀ (sub_pos.mpr hl)] at hs
  apply (Real.log_le_iff_le_exp (Profile.safe hr.base (hp.trans hl).le hw₀).1).mp
  have h₀ := (Profile.safe hr.base hp.le hw₀).2
  change _ ≤ -((u-a)*B₀)
  unfold Dloss at *
  linarith

theorem Late.small_pow (h : Late r t ζ) {i : ℕ} (hi : 1 ≤ i) :
    ζ^i ≤ 1/64 :=
  le_trans (by simpa using pow_le_pow_of_le_one h.pos.le h.unit hi) h.small

end
end Flagship.Containers.Routing.Precision
