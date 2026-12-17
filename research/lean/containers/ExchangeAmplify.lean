import PrecisionComparison

/-!
# The coefficient four for any fixed bound on matroid participation
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}


variable {C' : Finset V} {P : Finset V → Prop} {f : V → ℕ}
         {ι : Type*} {D : Finset ι} {L : ι → Finset V} {Q : ι → Finset V → Prop}
         {b₀ : ℕ}

theorem static_local [Fintype V] (h : LocalSystem H W D L Q b₀)
    (hr : ranked H W r) : ∃ J, Static H W J b₀ := by
  have hr' : Based H W := fun E he => ⟨(hr E he).1,(hr E he).2.1⟩
  obtain ⟨J,hj,hu⟩ := local_assignment h hr'
  refine ⟨J,hj,fun X hx => ?_⟩
  unfold edits
  exact_mod_cast hu X hx

theorem precision_local [Fintype V] (h : LocalSystem H W D L Q b₀)
    (hb : 1 ≤ b₀) (hr : ranked H W r) (hR : r ≤ 2^k)
    (hx : 3 ≤ x) (hk : x ≤ k + (1:ℝ)) (hq : 0 < q)
    (hh : b₀ * (4096*k*q) * x * (x+1) ≤ p) (hp' : p ≤ 1)
    (ht : Heavy q y H) :
    coin W p (okay H) ≤ Real.exp (-(p*y / (((x+1)/(x-1))^2 * q))) := by
  obtain ⟨_,hj⟩ := static_local h hr
  exact static_probability hj (by exact_mod_cast hb) hr hR hx hk hq hh hp' ht

theorem all_local_tail [Fintype V] (h : LocalSystem H W D L Q b₀)
    (hb : 1 ≤ b₀) (hr : ranked H W r) (hr' : 2 ≤ r) (hq : 0 < q)
    (hp : 294912 * b₀ * Real.log r * q ≤ p) (hp' : p ≤ 1)
    (ht : Heavy q (4*δ*q*W.card) H) :
    coin W p (okay H) ≤ Real.exp (-(δ*p*W.card)) := by
  obtain ⟨k,hk,hR,hk'⟩ := dyadic_rank hr'
  have h₀ : 4 ≤ (k:ℝ) := by exact_mod_cast hk
  have h₁ := mul_le_mul_of_nonneg_right hk' (show 0 ≤ (b₀:ℝ)*q by positivity)
  have hh : (b₀:ℝ) * (4096*k*q) * 3 * (3+1) ≤ p := by linarith
  refine (precision_local h hb hr hR (by norm_num) (by linarith) hq hh hp' ht).trans ?_
  apply le_of_eq
  congr 2
  norm_num
  field_simp



end
end Flagship.Containers.Routing
