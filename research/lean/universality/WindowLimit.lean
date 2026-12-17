import WindowShadow

/-!
# Poisson law for the uncovered vertices with an arbitrary fixed centering
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}


theorem falling_limit (s : ℕ) :
    Tendsto (fun n : ℕ => (n.descFactorial s : ℝ)/(n:ℝ)^s) atTop (𝓝 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h : Tendsto (fun n : ℕ => (1:ℝ) - (s:ℝ)/n) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds (x:=(1:ℝ)) |>.sub
        (tendsto_const_nhds (x:=(s:ℝ)) |>.div_atTop tendsto_natCast_atTop_atTop)
    have ht := h.mul ih
    rw [one_mul] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop s,eventually_gt_atTop (0:ℕ)] with n hn h₀
    rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hn,pow_succ]
    field_simp

theorem bin_exp_limit (x : ℝ) (s : ℕ) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n.choose s:ℝ)*
      Real.exp (-s*(Real.log n+x) + e n)) atTop (𝓝 (monoTerm (Real.exp (-x)) s)) := by
  have ht := ((falling_limit s).mul_const (monoTerm (Real.exp (-x)) s)).mul he.rexp
  rw [one_mul,Real.exp_zero,mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hh : 0 < s.factorial := Nat.factorial_pos s
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,monoTerm,Real.exp_add,
    show -(s:ℝ)*(Real.log n+x) = (s:ℝ)*(-x) - (s:ℝ)*Real.log n by ring,Real.exp_sub,
    Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by positivity)]
  field_simp

theorem window_moments (hΔ : 2 ≤ Δ) (x : ℝ) (s : ℕ) :
    Tendsto (fun n => binPrice (pairs n) (window n Δ x) (isolatedCount Δ) s) atTop
      (𝓝 (monoTerm (Real.exp (-x)) s)) := by
  have ha := (starError_zero Δ s x).neg
  rw [neg_zero] at ha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (bin_exp_limit x s ha)
    (bin_exp_limit x s (starError_zero Δ s x)) ?_ ?_
  · simpa only [sub_eq_add_neg] using (squeeze_moment hΔ x s).mono fun _ he => he.1
  · exact (squeeze_moment hΔ x s).mono fun _ he => he.2

theorem window_point (hΔ : 2 ≤ Δ) (x : ℝ) (s : ℕ) :
    Tendsto (fun n => coin (pairs n) (window n Δ x) fun G => mark (isolatedCount Δ G = s))
      atTop (𝓝 (poissonOne (Real.exp (-x)) s)) :=
  via_moments ((window_bounds hΔ x).mono fun _ h => ⟨h.1,h.2.2.1⟩) (window_moments hΔ x) s

theorem window_poisson (hΔ : 2 ≤ Δ) (x : ℝ) (s : ℕ) :
    Tendsto (fun n => coin (pairs n) (window n Δ x) fun G => mark (isolatedCount Δ G ≤ s))
      atTop (𝓝 (poissonLE (Real.exp (-x)) s)) :=
  via_moments_le ((window_bounds hΔ x).mono fun _ h => ⟨h.1,h.2.2.1⟩) (window_moments hΔ x) s


end
end Flagship.Containers.Routing.Universality.Pivot
