import HitRoom

/-!
# Universality from the first step of complete clique coverage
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

namespace Hit

open OrderLaw
variable {R Q : Finset (Host n)}

theorem none_limit (hΔ : 2 ≤ Δ) (x : ℝ) :
    Tendsto (fun n => noneLeft n Δ (window n Δ x)) atTop (𝓝 (coveredLaw x)) := by
  rw [←none_law]
  exact window_poisson hΔ x 0

theorem choose_cuts (he : 0 < ε) :
    ∃ x y : ℝ, x < y ∧ coveredLaw y + (Real.exp (-x) - Real.exp (-y)) < ε := by
  have h₁ : Tendsto coveredLaw atBot (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop)
  obtain ⟨y,hy⟩ := (h₁.eventually_lt_const he).exists
  have h₂ : Tendsto (fun x : ℝ => coveredLaw y + (Real.exp (-x) - Real.exp (-y)))
      (𝓝[<] y) (𝓝 (coveredLaw y)) := by
    simpa only [ContinuousWithinAt,sub_self,add_zero] using
      (show Continuous (fun x : ℝ => coveredLaw y + (Real.exp (-x) - Real.exp (-y)))
        by fun_prop).continuousWithinAt (x:=y) (s:=Set.Iio y)
  obtain ⟨x,hx,hxy⟩ := (Eventually.and (show ∀ᶠ x in 𝓝[<] y, x < y from self_mem_nhdsWithin)
    (h₂.eventually_lt_const hy)).exists
  exact ⟨x,y,hx,hxy⟩

/-- Conditional only on the ordinary clique-factor hitting theorem at divisible orders.
For every order, all stages after full clique coverage are universal with high probability. -/
theorem from_coverage (hΔ : 2 ≤ Δ) (hi : HKMP Δ) :
    Tendsto (fun n => lateRate n Δ) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro x hx
    refine Eventually.of_forall fun n => hx.trans_le ?_
    rw [lateRate,←mean_const (pairs n) 0]
    exact mean_order fun _ _ => mark_nonneg _
  intro ε he
  obtain ⟨x,y,hxy,hε⟩ := choose_cuts he
  obtain ⟨ha,ha'⟩ := breakPoint_range (show 3 ≤ Δ+1 by omega)
  have hx := avgZ_limit hΔ x
  have hy := avgZ_limit hΔ y
  have hd := deficit_limit hΔ hi ha ha' x
  have hl := (((none_limit hΔ y).add ((((spare_vanish hΔ ha).mul
    (hx.const_mul ((Δ+1).choose 2:ℝ))).add hx).sub hy)).add (hd.add (slack_vanish.const_mul 2)))
  rw [zero_mul,zero_add,mul_zero,add_zero,add_zero] at hl
  filter_upwards [hl.eventually_lt_const hε,late_fixed hΔ hxy] with n hh ht
  exact ht.trans_lt hh

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
