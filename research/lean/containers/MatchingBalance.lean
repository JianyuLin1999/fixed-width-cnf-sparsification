import MatchingBracket

/-!
# Exact balancing with integral block counts down to arbitrarily small densities
-/
namespace Flagship.Containers.Test
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {V : Type*} {r d i j k m n : ℕ} {a b p u x η : ℝ}

namespace Board


theorem amplify (ha : 0 < a) (hx : 0 < x) (h : x < b) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → x^m ≤ a*b^m := by
  have ht : 1 < b/x := (one_lt_div hx).mpr h
  obtain ⟨m₀,h₀⟩ := pow_unbounded_of_one_lt (1/a) ht
  refine ⟨m₀,?_⟩
  intro m hm
  have hu := h₀.le.trans (pow_le_pow_right₀ ht.le hm)
  rw [div_pow,div_le_div_iff₀ ha (pow_pos hx _),one_mul,mul_comm] at hu
  exact hu

theorem tune (ha' : a ≤ 1)
    (hx : 0 < x) (hx' : x ≤ b) (hb : b < 1/2)
    (h₁ : (1-x^i)^m ≤ a*((1-x^(i+1))^k)^m)
    (h₂ : (1-b^(i+1))^k ≤ 1-b^i) :
    ∃ p : ℝ, x ≤ p ∧ p ≤ b ∧
      a^i*(1-p^i)^m = a^(i+1)*(1-p^(i+1))^(k*m) := by
  let f := fun y : ℝ => a*((1-y^(i+1))^k)^m - (1-y^i)^m
  have hf : ContinuousOn f (Set.Icc x b) := by unfold f; fun_prop
  have ht : f b ≤ 0 := by
    have h₀ : 0 ≤ 1-b^(i+1) :=
      sub_nonneg.mpr (pow_le_one₀ (hx.le.trans hx') (by linarith))
    exact sub_nonpos.mpr ((mul_le_of_le_one_left (by positivity) ha').trans
      (pow_le_pow_left₀ (pow_nonneg h₀ _) h₂ _))
  obtain ⟨p,⟨hp,hp'⟩,he⟩ := intermediate_value_Icc' hx' hf
    (show (0:ℝ) ∈ Set.Icc (f b) (f x) from ⟨ht,sub_nonneg.mpr h₁⟩)
  refine ⟨p,hp,hp',?_⟩
  rw [pow_succ a,pow_mul,mul_assoc,sub_eq_zero.mp he]

theorem large (hx : 0 < x) (j m₀ : ℕ) (u : ℝ) :
    ∃ m : ℕ, 0 < m ∧ m₀ ≤ m ∧ u < m*x^j := by
  obtain ⟨n,hn⟩ := exists_nat_gt (u/x^j)
  refine ⟨n+m₀+1,by omega,by omega,?_⟩
  apply (div_lt_iff₀ (pow_pos hx _)).mp
  exact hn.trans_le (by exact_mod_cast (show n ≤ n+m₀+1 by omega))

theorem calibrate (hi : 0 < i) (hij : j = i ∨ j = i+1)
    (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b < 1/2) (u : ℝ) :
    ∃ (m n : ℕ) (p : ℝ), 0 < m ∧ 0 < p ∧ p ≤ b ∧ u < n*p^j ∧
      a^i*(1-p^i)^m = a^j*(1-p^j)^n := by
  rcases hij with rfl|rfl
  · obtain ⟨m,hm,_,h⟩ := large hb j 0 u
    exact ⟨m,m,b,hm,hb,le_rfl,h,rfl⟩
  obtain ⟨k,x,hk,hx,hx',h₁,h₂⟩ := bracket hi hb hb'
  have h₀ : 0 < 1-x^i := sub_pos.mpr (pow_lt_one₀ hx.le (by linarith) hi.ne')
  obtain ⟨m₀,h₀⟩ := amplify ha h₀ h₁
  obtain ⟨m,hm,h₃,h₄⟩ := large hx (i+1) m₀ u
  obtain ⟨p,hp,hp',he⟩ := tune ha' hx hx' hb' (h₀ m h₃) h₂
  refine ⟨m,k*m,p,hm,hx.trans_le hp,hp',h₄.trans_le ?_,he⟩
  exact mul_le_mul (by exact_mod_cast (show m ≤ k*m by simpa using Nat.mul_le_mul_right m hk))
    (pow_le_pow_left₀ hx.le hp _) (by positivity) (by positivity)

end Board

end
end Flagship.Containers.Test
