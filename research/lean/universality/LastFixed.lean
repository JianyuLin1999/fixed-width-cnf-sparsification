import LastComparison

/-!
# A fixed number of omissions and all steps with one more uncovered vertex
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

namespace Hit.Last
open OrderLaw Twins
variable {R Q : Finset (Host n)} {σ : Fin m ↪ Fin n} {τ : Fin (m+1) ↪ Fin n}

theorem cut_choice (s : ℕ) (he : 0 < ε) :
    ∃ x y : ℝ, x < y ∧ poissonLE (Real.exp (-y)) s + (Real.exp (-x) - Real.exp (-y)) < ε := by
  obtain ⟨y,hy⟩ := ((lower_cut s).eventually_lt_const he).exists
  let c := poissonLE (Real.exp (-y)) s
  have h₂ : Tendsto (fun x : ℝ => c + (Real.exp (-x) - Real.exp (-y))) (𝓝[<] y) (𝓝 c) := by
    simpa only [ContinuousWithinAt,sub_self,add_zero] using
      (show Continuous (fun x : ℝ => c + (Real.exp (-x) - Real.exp (-y)))
        by fun_prop).continuousWithinAt (x:=y) (s:=Set.Iio y)
  obtain ⟨x,hx,hxy⟩ := (Eventually.and (show ∀ᶠ x in 𝓝[<] y, x < y from self_mem_nhdsWithin)
    (h₂.eventually_lt_const hy)).exists
  exact ⟨x,y,hx,hxy⟩

theorem fixed (hΔ : 2 ≤ Δ) (hs : 0 < s) (hxy : x < y) :
    let a := Pin.allocation (Δ+1)
    ∀ᶠ n : ℕ in atTop, ¬(Δ+1) ∣ (n-s+1) →
      failureRate n Δ s ≤ cut n Δ s (window n Δ y) +
        (spare n Δ a * (((Δ+1).choose 2:ℝ) * avgZ n Δ (window n Δ x)) +
          avgZ n Δ (window n Δ x) - avgZ n Δ (window n Δ y)) +
        trial n (window n Δ x) (Twins.toll Δ s (fee Δ s n)) := by
  intro a
  have ha := Pin.allocation_pos (show 3 ≤ Δ+1 by omega)
  filter_upwards [Pin.boosted hΔ hs,Pin.funds_ok hΔ,window_bounds hΔ x,window_bounds hΔ y,
    reserve_space hΔ ha hxy,cheap hΔ x a] with n hb hq hx hy hu ht
  intro h
  exact compare hx.1 hq.1 hu hy.2.2.1 (by unfold spare rate; positivity) ht hs (hb h)

theorem fixed_limit (hΔ : 2 ≤ Δ) (hi : HKMP Δ) (hs : 0 < s) :
    Tendsto (fun n => failureRate n Δ s) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro x hx
    refine Eventually.of_forall fun n => hx.trans_le ?_
    rw [failureRate,←mean_const (pairs n) 0]
    exact mean_order fun _ _ => mark_nonneg _
  intro ε he
  obtain ⟨x,y,hxy,hε⟩ := cut_choice s he
  have ha := Pin.allocation_pos (show 3 ≤ Δ+1 by omega)
  have hx := avgZ_limit hΔ x
  have hy := avgZ_limit hΔ y
  have hl := (((window_poisson hΔ y s).add ((((spare_vanish hΔ ha).mul
    (hx.const_mul ((Δ+1).choose 2:ℝ))).add hx).sub hy)).add (charged_limit hΔ hi x s))
  rw [zero_mul,zero_add,add_zero] at hl
  filter_upwards [hl.eventually_lt_const hε,fixed hΔ hs hxy] with n hh ht
  by_cases hn : (Δ+1) ∣ (n-s+1)
  · unfold failureRate
    simp only [failure,hn,not_true_eq_false,false_and,mark_false (by simp : ¬False),mean_const]
    exact he
  exact (ht hn).trans_lt hh

end Hit.Last

end
end Flagship.Containers.Routing.Universality.Pivot
