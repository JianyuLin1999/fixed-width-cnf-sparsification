import WalkUniform

/-!
# Entropy and the normalized row threshold
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real Filter Topology

def fraction (t : ℝ) := (1-tanh t)/2

theorem fraction_pos (t : ℝ) : 0 < fraction t :=
  half_pos (sub_pos.mpr (tanh_lt_one t))

theorem normalized (m : ℕ) (t : ℝ) : slack m t = m * fraction t := by
  unfold slack fraction
  ring

theorem fraction_cont (t : ℝ) : ContinuousAt fraction t :=
  (continuousAt_const.sub (tanh_derivative t).continuousAt).div_const 2

theorem diff (t : ℝ) : HasDerivAt rate (t * (1 / cosh t ^ 2)) t := by
  have hd := ((hasDerivAt_id' t).mul (tanh_derivative t)).sub
    ((hasDerivAt_cosh t).log (cosh_pos t).ne')
  rw [←tanh_eq_sinh_div_cosh,one_mul,add_sub_cancel_left] at hd
  exact hd

theorem rising (ha : 0 ≤ a) (hab : a < b) : rate a < rate b := by
  let g := fun x : ℝ => x * (1 / cosh x ^ 2)
  have hc : Continuous rate := continuous_iff_continuousAt.mpr fun t => (diff t).continuousAt
  obtain ⟨z,hz,hg⟩ := exists_hasDerivAt_eq_slope rate g hab hc.continuousOn (fun t _ => diff t)
  have hp : 0 < g z := mul_pos (ha.trans_lt hz.1) (one_div_pos.mpr (sq_pos_of_pos (cosh_pos z)))
  rw [hg] at hp
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hab)).mp hp)

theorem under (ht : 0 < t) : rate t < log 2 := by
  have h₁ : exp t ≤ cosh t * 2 := by
    rw [cosh_eq]
    linarith [exp_pos (-t)]
  have h₂ := log_le_log (exp_pos t) h₁
  rw [log_exp,log_mul (cosh_pos t).ne' (by norm_num)] at h₂
  unfold rate
  linarith [mul_lt_mul_of_pos_left (tanh_lt_one t) ht]

theorem available (hm : 0 < m) (hr : 0 < r) (ht : 0 < t)
    (hh : (r:ℝ)*exp (-m*rate t) ≤ 1/2) :
    fraction t ≤ threshold m r / m := by
  have hs : 0 < slack m t := (normalized m t).symm ▸
    mul_pos (by exact_mod_cast hm : (0:ℝ) < m) (fraction_pos t)
  rw [le_div_iff₀ (by positivity : (0:ℝ) < m),mul_comm,←normalized]
  refine le_csSup ⟨relaxed m r 1,fun x hx => upper hm hr (by norm_num) x (test hr hx)⟩
    (Or.inr ⟨hs,?_⟩)
  intro U _ _ J h q hq
  exact entropy h hm hq (div_pos (zero_lt_one.trans_le hq) hs) ht
    (div_mul_cancel₀ _ hs.ne').symm.le hh

theorem nonnegative (hm : 0 < m) (hr : 0 < r) : 0 ≤ threshold m r :=
  le_csSup ⟨relaxed m r 1,fun x hx => upper hm hr (by norm_num) x (test hr hx)⟩
    (Or.inl rfl)

end
end Flagship.Containers.Routing.Half.Walk
