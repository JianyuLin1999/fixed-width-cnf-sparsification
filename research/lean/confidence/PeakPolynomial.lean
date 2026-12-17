import PeakDelay

/-!
# Polynomial prefactors for every rank and arbitrary cover cost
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

theorem compare_delay (hw : ∀ v, 0 < w v) (hh : 12 ≤ h)
    (hr : ranked H W k) (hk : k ≤ 2^h) (hc : Costly H w T)
    (ht : 0 ≤ t) (hb : 1 ≤ b) (hu : delay h * b^2 ≤ t*(b-1)) :
    survive H W w t ≤ Real.exp (-(t*T)) + Real.exp (-(t/b-delay h)) := by
  refine amplify hr hw hc ht hb ?_ (delay_envelope hh hw hk ht hb le_rfl)
  have hp : 0 < b := by linarith
  rw [sub_mul,show t/b*b^2=t*b by field_simp]
  linarith

theorem shifted (hw : ∀ v, 0 < w v) (hh : 12 ≤ h)
    (hr : ranked H W k) (hk : k ≤ 2^h) (hc : Costly H w T)
    (hu : 4*delay h ≤ t) :
    survive H W w t ≤ Real.exp (-(t*T)) + Real.exp (-(t-3*delay h)) := by
  have hh' := delay_min h
  have ht : 0 < t := by linarith
  obtain ⟨hb,hx,hy⟩ := shift (by linarith : 0 ≤ delay h/2) (by linarith) ht
  rw [show 6*(delay h/2)=3*delay h by ring] at hx hy
  rw [show 2*(delay h/2)=delay h by ring] at hy
  exact amplify hr hw hc ht.le hb hx (delay_envelope hh hw hk ht.le hb hy)

theorem polynomial (hw : ∀ v, 0 < w v) (hh : 12 ≤ h)
    (hr : ranked H W k) (hk : k ≤ 2^h) (hc : Costly H w T) (ht : 0 ≤ t) :
    survive H W w t ≤ Real.exp (-(t*T)) + Real.exp (4*delay h-t) := by
  rcases le_total (4*delay h) t with hu|hu
  · apply le_trans (shifted hw hh hr hk hc hu)
    exact add_le_add le_rfl (Real.exp_le_exp.mpr (by linarith [delay_min h]))
  have hm : Costly H w 0 := fun A _ => nn hw A
  have he := delay_bound hh ht hw hr hk hm le_rfl zero_le_one
  rw [mul_zero,neg_zero,Real.exp_zero] at he
  exact he.trans ((Real.one_le_exp (by linarith : 0 ≤ 4*delay h-t)).trans
    (le_add_of_nonneg_left (Real.exp_pos _).le))

theorem polynomial_half (hw : ∀ v, 0 < w v) (hh : 12 ≤ h)
    (hr : ranked H W k) (hk : k ≤ 2^h) (hc : Costly H w T) (ht : 0 ≤ t)
    (hT : 1/2 ≤ T) :
    survive H W w t ≤ Real.exp (-(t*T)) + Real.exp (3*delay h-t) := by
  rcases le_total (4*delay h) t with hu|hu
  · simpa only [neg_sub] using shifted hw hh hr hk hc hu
  have hm : Costly H w (1/2) := fun A ha => hT.trans (hc A ha)
  apply le_trans (delay_bound hh ht hw hr hk hm (by norm_num) (by norm_num))
  apply le_add_of_nonneg_of_le (Real.exp_pos _).le
  exact Real.exp_le_exp.mpr (by linarith [delay_min h])

end
end Flagship.Containers.Routing.Precision
