import AnchorScale
import LiftSharp

/-!
# Spanning one-density universality without a preparation hypothesis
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

variable {K L M c : ℕ} {X Y Z : Finset (Fin n)} {e e' : Fin n → Fin n}
variable {R Q : Finset (Fin n → Fin n)} {o v' r' t' : Fin n}

/-- At spanning order we prove the needed specialization of the two preparation
lemmas. The strategy of covering the exceptional vertices and then using a random
permutation is due to Campos, P. Morris, R. Morris and Riordan. -/
theorem preparation_bound (ha : 0 < α) (Δ : ℕ) :
    ∀ᶠ n in atTop, ∀ p : ℝ, 0 < p → p ≤ 1 →
      prepError n Δ (Universality.factor α n) p ≤ 1/(n:ℝ) := by
  obtain ⟨L,hL⟩ := exists_nat_gt (1/α)
  have hl : 0 < L := by
    exact_mod_cast (lt_trans (by positivity : (0:ℝ) < 1/α) hL)
  have hl' : 1 ≤ α*L := ((div_lt_iff₀' ha).mp hL).le
  filter_upwards [event_scale ha hl hl' Δ] with n hn
  obtain ⟨_,_,_,_,h⟩ := hn
  exact fun _ hp hu => finite_preparation h hp hu

theorem preparation (Δ : ℕ) : Preparatory Δ := by
  intro α ha b hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_one_div_atTop_nhds_zero_nat ?_ ?_
  · filter_upwards [hb] with n hn
    change 0 ≤ coin (pairs n) (b n) _
    rw [←coin_fixed (pairs n) (b n) 0]
    refine coin_mono hn.1.le hn.2 fun G _ => ?_
    unfold defect;split <;> norm_num
  filter_upwards [hb,preparation_bound ha Δ] with n hn h
  exact h _ hn.1 hn.2

theorem one_density_universal (hΔ : 2 ≤ Δ) (hρ : 1 ≤ ρ) (he : 0 < ε)
    (p : ℕ → ℝ) (hp : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-1/ρ+ε) ≤ p n ∧ p n ≤ 1) :
    Tendsto (fun n => universalError n Δ ρ (p n)) atTop (𝓝 0) :=
  spanning hΔ hρ he (preparation Δ) p hp

theorem full_degree_universal (hΔ : 2 ≤ Δ) (he : 0 < ε)
    (p : ℕ → ℝ) (hp : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-2/((Δ:ℝ)+1)+ε) ≤ p n ∧ p n ≤ 1) :
    Tendsto (fun n => degreeSuccess n Δ (p n)) atTop (𝓝 1) :=
  degree_upper hΔ he (preparation Δ) p hp

theorem sharp_from_cliques (hΔ : 2 ≤ Δ) (he : 0 < ε) (he' : ε < 1)
    (hc : CliqueInput Δ) (p : ℕ → ℝ) (hp : ∀ᶠ n : ℕ in atTop, 0 ≤ p n ∧ p n ≤ 1) :
    ((∀ᶠ n : ℕ in atTop, p n ≤ (1-ε)*critical n Δ) →
      Tendsto (fun n => degreeSuccess n Δ (p n)) atTop (𝓝 0)) ∧
    ((∀ᶠ n : ℕ in atTop, (1+ε)*critical n Δ ≤ p n) →
      Tendsto (fun n => degreeSuccess n Δ (p n)) atTop (𝓝 1)) :=
  qualitative_threshold hΔ he he' (preparation Δ) hc p hp

end
end Flagship.Containers.Routing.Universality.Pivot
