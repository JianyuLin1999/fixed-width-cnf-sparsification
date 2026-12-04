import KAttained
import KSampleCover
import KSampleOptimum
import KScaleRate

/-! Necessary density for every feasible cover. The matching upper bound is
only a quantified hypothesis of the last theorem. It is not an axiom. -/
namespace ExactWidth.Hard
open Finset Filter Phase3.StandardModel Phase3.DensityRate Phase9.MainBound
open FixedWidthKernel.Scale
open scoped Classical

theorem discrete_rate (k : ℕ) (hk : 2≤k) : ∀ᶠ u : ℕ in atTop,
    ∀ C ε : ℝ, 0<ε → C≤(budget k u:ℝ) → SparsifiesAt k C ε →
      Real.logb 2 (((k-1:ℕ):ℝ)*(u:ℝ)/k) ≤ 24*(k:ℝ)*ε*(height k u:ℝ) := by
  classical
  filter_upwards [eventually_hard k hk,eventually_ge_atTop k] with u hard hu
  obtain ⟨R,H,_,non,_,_,edges,occ,safe,_,each⟩ := hard
  intro C ε _ cost feasible
  have up : 0<u := by omega
  have kp : 0<k-1 := by omega
  have den : 0<(((k-1:ℕ):ℝ)*u) := mul_pos (by exact_mod_cast kp) (by exact_mod_cast up)
  have bp : 0<fraction k u := div_pos (by exact_mod_cast (show 0<k by omega)) den
  have vp : 0<Fintype.card (V k u) := by simp only [V,height,Fintype.card_fin]; positivity
  have dp : 0<(24*(k:ℝ)) := by positivity
  have rate := ExactWidth.Cover.visible_rate H R k (budget k u) (fraction k u) (24*k) C ε
    vp non bp dp cost edges occ safe (by
      intro t G hG wid sound
      have raw := (each t).2.1 G (by simpa only [V,Fintype.card_fin] using hG) wid sound
      simpa only [Prefix.models_card,Prefix.assignments_card,Nat.cast_pow] using raw) feasible
  simpa only [fraction,inv_div,V,Fintype.card_fin] using rate

/-- Unconditional lower bound against every feasible density. In particular
there is no external published upper bound among the hypotheses here. -/
theorem density_lower (k : ℕ) (hk : 2≤k) :
    ∃ a δ : ℝ, 0<a ∧ 0<δ ∧ ∀ C ε : ℝ, 0<ε → ε≤δ →
        SparsifiesAt k C ε → a*Optimum.profile k ε≤C :=
  from_discrete_logb k hk (SparsifiesAt k) (discrete_rate k hk)

/-- Same lower bound for the real infimum when its defining set is nonempty. -/
theorem infimum_lower (k : ℕ) (hk : 2≤k) :
    ∃ a δ : ℝ, 0<a ∧ 0<δ ∧ ∀ ε : ℝ, 0<ε → ε≤δ →
      (Optimum.feasible k ε).Nonempty → a*Optimum.profile k ε≤Optimum.density k ε := by
  obtain ⟨a,δ,ap,dp,lo⟩ := density_lower k hk
  exact ⟨a,δ,ap,dp,fun ε hp hs ne => Optimum.lower ne (fun C _ fit => lo C ε hp hs fit)⟩

/-- For an upper bound from the literature the exact statement needed from it
is isolated here as an ordinary logical premise. -/
theorem tight_if_occurrence_upper (k : ℕ) (hk : 2≤k)
    (external : ∃ b σ : ℝ, 0<b ∧ 0<σ ∧ ∀ ε : ℝ, 0<ε → ε≤σ →
      ∃ D : ℕ, OccurrenceSparsifiesAt k D ε ∧ (D:ℝ)≤b*Optimum.profile k ε) :
    ∃ l r δ : ℝ, 0<l ∧ 0<r ∧ 0<δ ∧ ∀ ε : ℝ, 0<ε → ε≤δ →
       l*Optimum.profile k ε ≤ Optimum.density k ε ∧
       Optimum.density k ε ≤ r*Optimum.profile k ε := by
  obtain ⟨a,τ,ap,tp,lo⟩ := density_lower k hk
  obtain ⟨b,σ,bp,sp,external⟩ := external
  exact Optimum.tight_of_occurrence ap bp tp sp (fun ε C ep es _ ok => lo C ε ep es ok) external

end ExactWidth.Hard
