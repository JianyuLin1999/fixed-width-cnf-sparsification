import ReuseConditional

/-!
# The full cost exponent for a tree with bounded occurrences
-/
namespace Flagship.Containers.Routing.Reused
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V R : Type*} [DecidableEq V] [DecidableEq R]
variable {P Q : Finset V → Prop} {W U X Y Z S E F T I J D : Finset V} {H A G B : Graph V}
variable {q p x y z t a b c d e h w δ : ℝ} {m k n i l r j : ℕ}
variable {L : Finset (V × Fin m) → Prop}
variable {O M K D₀ : Finset (V × Fin m)} {J₀ : Graph (V × Fin m)}

theorem double_sample (h : Model H W m r) (hb : Based H W) (hq : 0 < q)
    (hs : Scale (m:ℝ) t r) (hy : Heavy q y H) :
    law W (8*(m:ℝ)^2*q*t) (okay H) ≤ Real.exp (-(2*(m:ℝ)^2*t*y)) := by
  obtain ⟨L,O,i,hr,hi,ho,h₁,h₂⟩ := h
  obtain ⟨f,_,hm,hf⟩ := budget hr ho hq (hs.reduce hr.bound hi)
  have ht := hs.time
  have h₃ := fun K hk => conditional hb hq.le ht.le hy h₁ h₂ hr ho hk (hm K hk)
  have hu := law_mono (by positivity : 0 ≤ 4*(m:ℝ)*q*t) h₃
  rw [law_scale,real_law W m _ (fun X => law W (4*(m:ℝ)^2*q*t) (fun Y => okay H (X ∪ Y))),
    law_union,show (m:ℝ)*(4*m*q*t)+4*m^2*q*t=8*m^2*q*t by ring] at hu
  exact hu.trans (mul_le_of_le_one_right (Real.exp_pos _).le hf)

theorem price (h : Model H W m r) (hb : Based H W)
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hq : 0 < q) (hy : Heavy q y H)
    (hp : 1024*(m:ℝ)^2*Real.log (2*m*r)*q ≤ p) :
    law W p (okay H) ≤ Real.exp (-(p/(4*q)*y)) := by
  let t := p/(8*(m:ℝ)^2*q)
  have ht : 128*Real.log (2*(m:ℝ)*r) ≤ t := by
    unfold t
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hs := start (show 1 ≤ (m:ℝ) by exact_mod_cast hm) hr ht
  have h₁ := double_sample h hb hq hs hy
  rw [show 8*(m:ℝ)^2*q*t=p by unfold t; field_simp,
    show 2*(m:ℝ)^2*t=p/(4*q) by unfold t; field_simp; ring] at h₁
  exact h₁

theorem density (h : Model H W m r) (hb : Based H W)
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hq : 0 < q) (hy : Heavy q (4*δ*q*W.card) H)
    (hp : 1024*(m:ℝ)^2*Real.log (2*m*r)*q ≤ p) (hp' : p ≤ 1) :
    coin W p (okay H) ≤ Real.exp (-(δ*p*W.card)) := by
  have h₁ : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have h₂ : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hl := Real.log_nonneg (show 1 ≤ 2*(m:ℝ)*r by nlinarith)
  have hn : 0 ≤ p := le_trans (by positivity) hp
  have h₃ := price h hb hm hr hq hy hp
  rw [show p/(4*q)*(4*δ*q*W.card) = δ*p*W.card by field_simp] at h₃
  refine (compare_coin hn hp' W (f:=okay H) ?_).trans h₃
  intro X Y hs
  by_cases hi : Legal H Y
  · simp [okay,hi,hi.mono hs]
  simp only [okay,if_neg hi]; split <;> norm_num

end
end Flagship.Containers.Routing.Reused
