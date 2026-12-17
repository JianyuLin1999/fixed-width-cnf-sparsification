import PeakSupremum

/-!
# The limiting second coefficient for each fixed rank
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

theorem window_choice (r : ℕ) (hT : 0 < T) (hu : T ≤ 1) (he : 0 < ε) :
    ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ 1/64 ∧ (r:ℝ)*ζ ≤ 1 ∧ ζ ≤ T ∧
      (T ≤ 1-2*ζ^2 ∨ T = 1) ∧ 10*ζ < ε := by
  have half (c : ℝ) (hc : 0 < c) :
      ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ 1/64 ∧ (r:ℝ)*ζ ≤ 1 ∧ ζ ≤ T ∧ ζ ≤ c ∧ 10*ζ < ε := by
    let x := min (1/64:ℝ) (min (1/(r+1:ℝ)) (min T (min c (ε/20))))
    have hx : 0 < x := by unfold x; positivity
    have hb : x ≤ x := le_rfl
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ :=
      (show x ≤ 1/64 ∧ x ≤ 1/(r+1:ℝ) ∧ x ≤ T ∧ x ≤ c ∧ x ≤ ε/20 from by
        simpa only [le_min_iff] using (show x ≤ min (1/64:ℝ) (min (1/(r+1:ℝ))
          (min T (min c (ε/20)))) from hb))
    exact ⟨x,hx,h₁,by linarith [(le_div_iff₀ (by positivity)).mp h₂],h₃,h₄,by linarith⟩
  rcases hu.eq_or_lt with h|h
  · obtain ⟨ζ,hz,h₁,h₂,h₃,_,h₅⟩ := half 1 zero_lt_one
    exact ⟨ζ,hz,h₁,h₂,h₃,Or.inr h,h₅⟩
  obtain ⟨ζ,hz,h₁,h₂,h₃,h₄,h₅⟩ := half ((1-T)/2) (by linarith)
  exact ⟨ζ,hz,h₁,h₂,h₃,Or.inl (by nlinarith),h₅⟩

theorem coefficient (i : ℕ) (hT : 0 < T) (hu : T ≤ 1) {strict : Bool}
    (hs : strict = true → T < 1) :
    Filter.Tendsto (fun t : ℝ => Real.exp t * (worst (i+1) T t strict - Real.exp (-(t*T))))
      Filter.atTop (nhds (i:ℝ)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨ζ,hz,h₁,h₂,h₃,h₄,h₅⟩ := window_choice (i+1) hT hu he
  apply Filter.eventually_atTop.mpr
  refine ⟨1/ζ^24,fun t ht => ?_⟩
  have h := late_of hz h₁ h₂ ((div_le_iff₀ (by positivity)).mp ht)
  obtain ⟨hl,hr⟩ := bracket h h₃ h₄ hs
  have ha := mul_le_mul_of_nonneg_left hl (Real.exp_pos t).le
  have hb := mul_le_mul_of_nonneg_left hr (Real.exp_pos t).le
  have eq : Real.exp t * Real.exp (-t) = 1 := by
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [congrArg (fun x : ℝ => i*x) eq,congrArg (fun x : ℝ => ζ*x) eq]

end
end Flagship.Containers.Routing.Precision
