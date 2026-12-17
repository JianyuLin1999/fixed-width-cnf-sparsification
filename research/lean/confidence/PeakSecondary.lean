import PeakGap

/-!
# Private links control the coefficient of the second exponential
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

theorem Late.down (h : Late r t ζ) (hi : i ≤ r) : Late i t ζ := by
  refine ⟨h.pos,h.small,h.rbound hi,le_trans ?_ h.time⟩
  linarith [show (i:ℝ) ≤ r by exact_mod_cast hi]

theorem light_sites (h : Late r t ζ) (hr : ranked H W r) (hw : ∀ v, 0 < w v)
    (hc : Costly H w T) (hT : ζ ≤ T) (hu : T ≤ 1-2*ζ^2)
    (hg : Best H W w α G) (he : t*α = ζ^3) (hs : ∑ v ∈ sites G W, w v ≤ ζ/16) :
    survive H W w t ≤ Real.exp (-(t*T)) := by
  obtain ⟨ha,ha',_⟩ := h.discount he
  have hb : 1 ≤ 1+ζ^2 := le_add_of_nonneg_right (sq_nonneg ζ)
  have hb' : 1+ζ^2 ≤ 2 := by linarith [h.small_pow (i:=2) (by decide)]
  exact (raise hr hw hc h.tp.le hb (pulse h hw W hb hb' h.product.2) hg ha.le
    (h.lift ha')).trans (h.gap hT hu hs he)

theorem heavy_sites (h : Late (i+1) t ζ) (hr : ranked H W (i+1)) (hw : ∀ v, 0 < w v)
    (hc : Costly H w T) (hg : Best H W w α G) (he : t*α = ζ^3)
    (hs : ζ/16 ≤ ∑ v ∈ sites G W, w v) :
    survive H W w t ≤ Real.exp (-(t*T)) + ζ^3*Real.exp (-t) +
      i*(1+8*ζ^2)*Real.exp (-(t*(1-α))) := by
  let S := sites G W
  obtain ⟨ha,_,ha'⟩ := h.discount he
  have hh (v) (hv : v ∈ S) :
      survive (branch H S v) (W \ S) w t ≤ i*(1+8*ζ^2)*Real.exp (-(t*(1-α))) := by
    by_cases hn : ∅ ∈ branch H S v
    · rw [null hn]; positivity
    exact boundary (h.down (Nat.le_succ _)) (link_rank hr hn) hw (link_price hw hg ha.le hv)
      (by linarith) (by linarith)
  have hp := pulsed h (outside_rank hr S) hw (outside_budget hw hc S)
  refine (mixture hw h.tp.le (sites_in _ _) hp hh).trans ?_
  refine add_le_add ?_ (mul_le_of_le_one_left (by positivity) (sub_le_self _ (Real.exp_pos _).le))
  rw [mul_add,←Real.exp_add,←Real.exp_add]
  refine add_le_add (Real.exp_le_exp.mpr (by unfold S; linarith)) ?_
  rw [←neg_add]
  exact h.decay (h.extra hs)

end
end Flagship.Containers.Routing.Precision
