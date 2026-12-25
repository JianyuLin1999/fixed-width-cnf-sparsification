import EdgeKernel

/-!
# Two rational barriers for the even part of the exponential kernel
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {a b c d h k m p q r s t u x y z θ δ T : ℝ}

def barrier (k x : ℝ) := 1 + x^2 / (12 + k*x^2)

def tangent (k x : ℝ) := 24*x / (12 + k*x^2)^2

theorem barSlope (hk : 0 ≤ k) (x : ℝ) : HasDerivAt (barrier k) (tangent k x) x := by
  have hs := (hasDerivAt_id' x).pow 2
  have he : 0 < 12 + k * x^2 := by positivity
  convert ((hs.div ((hs.const_mul k).const_add 12) he.ne').const_add 1) using 1 <;> try rfl
  simp only [tangent,Pi.pow_apply]
  field_simp
  ring

theorem barTest (hk : 0 ≤ k) (x : ℝ) :
    x*tangent k x - barrier k x + barrier k x ^ 2 - x^2/4 =
    x^4*(1-5*k-k^2*x^2/4)/(12+k*x^2)^2 := by
  have he : 0 < 12 + k * x^2 := by positivity
  unfold tangent barrier
  field_simp
  ring

theorem barGap (hx : 0 < x) (hk : 0 ≤ k) : 0 < evenPart x + barrier k x - 1 := by
  rw [evenPart,keq hx,barrier]
  have := den hx
  rw [show ∀ a b c : ℝ, a+b+(1+c)-1=a+b+c from fun _ _ _ => by ring]
  positivity

theorem below (ht : 0 ≤ t) : barrier (1/5) t ≤ evenPart t := by
  let k : ℝ := 1/5
  have hk : 0 ≤ k := by norm_num [k]
  have hb : ContinuousOn (barrier k) (Set.Icc 0 t) :=
    fun x _ => (barSlope hk x).continuousAt.continuousWithinAt
  by_contra! hh
  obtain ⟨x,hx,h₁,h₂⟩ := lastDrop (F:=fun x => evenPart x - barrier k x)
    (g:=fun x => slope x + 1/2 - tangent k x) ht
    (by simp [evenPart,kzero,barrier]) (sub_neg.mpr hh)
    ((econt.mono Set.Icc_subset_Ici_self).sub hb)
    fun x hx => (ederiv hx.1).sub (barSlope hk x)
  have hd := barTest hk x
  have hn : x^4*(1-5*k-k^2*x^2/4)/(12+k*x^2)^2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (by unfold k; nlinarith [sq_nonneg x])) (sq_nonneg _)
  nlinarith only [hd,hn,riccati hx.1,mul_neg_of_pos_of_neg hx.1 h₂,
    mul_neg_of_neg_of_pos h₁ (barGap hx.1 hk)]

theorem above (ht : 0 ≤ t) (hu : t ≤ 2) : evenPart t ≤ barrier (1/6) t := by
  let k : ℝ := 1/6
  have hk : 0 ≤ k := by norm_num [k]
  have hb : ContinuousOn (barrier k) (Set.Icc 0 t) :=
    fun x _ => (barSlope hk x).continuousAt.continuousWithinAt
  by_contra! hh
  obtain ⟨x,hx,h₁,h₂⟩ := lastDrop (F:=fun x => barrier k x - evenPart x)
    (g:=fun x => tangent k x - (slope x + 1/2)) ht
    (by simp [evenPart,kzero,barrier]) (sub_neg.mpr hh)
    (hb.sub (econt.mono Set.Icc_subset_Ici_self))
    fun x hx => (barSlope hk x).sub (ederiv hx.1)
  have hd := barTest hk x
  have hn : 0 ≤ x^4*(1-5*k-k^2*x^2/4)/(12+k*x^2)^2 :=
    div_nonneg (mul_nonneg (by positivity)
      (by unfold k; nlinarith [hx.1,hx.2])) (sq_nonneg _)
  nlinarith only [hd,hn,riccati hx.1,mul_neg_of_pos_of_neg hx.1 h₂,
    mul_neg_of_neg_of_pos h₁ (barGap hx.1 hk)]

theorem even_one (ht : 0 ≤ t) : 1 ≤ evenPart t :=
  le_trans (by unfold barrier; exact le_add_of_nonneg_right (by positivity)) (below ht)

end
end Flagship.Containers.Routing.Precision.Dyad.Exact
