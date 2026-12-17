import TwinBound

/-!
# Uniform small bias for a fixed number of exceptional vertices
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

namespace Twins
variable {π : Equiv.Perm (Fin n)}

theorem shield_cap (hΔ : 2 ≤ Δ) (x : ℝ) (s : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ U : Finset (Fin n), U.card = 2*s →
      ((n:ℝ)^s)^2 * coin (pairs n) (window n Δ x) (shield complete (fans Δ U)) ≤
        Real.exp (1 - 2*s*x) := by
  filter_upwards [stars_eventually hΔ x (2*s),
    (starError_zero Δ (2*s) x).eventually_le_const zero_lt_one,
    eventually_gt_atTop (0:ℕ)] with n hh hu hn U hc
  have h := (hh U hc _ Subset.rfl (fans_sub ..)).2
  refine le_trans (mul_le_mul_of_nonneg_left h (sq_nonneg _)) ?_
  have he : ((n:ℝ)^s)^2 = Real.exp (↑(2*s:ℕ) * Real.log n) := by
    rw [Real.exp_nat_mul,Real.exp_log (by positivity),mul_comm,←pow_mul]
  rw [he,←Real.exp_add,Real.exp_le_exp]
  push_cast at *
  linarith

theorem bias (hΔ : 2 ≤ Δ) (x : ℝ) (s : ℕ) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ S : Finset (Fin n), S.card = s →
      ∀ f : Host n → ℝ, blind (block S) f → (∀ G ⊆ pairs n, 0 ≤ f G ∧ f G ≤ 1) →
      coin (pairs n) (window n Δ x) f ≤ η →
      (n:ℝ)^s * (coin (pairs n) (window n Δ x) fun G => f G * mark (S ⊆ unhit Δ G)) ≤ ε := by
  let M := Real.exp (1 - 2*s*x)
  let a := ε/M
  have hm : 0 < M := Real.exp_pos _
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a*ε,by positivity,?_⟩
  filter_upwards [shield_cap hΔ x s,window_bounds hΔ x,eventually_ge_atTop (2*s)] with
    n hc hp hn S hs f hf hf' h
  obtain ⟨T,hd,ht⟩ := other (S:=S) (by omega)
  have hu : (S ∪ T).card = 2*s := by rw [card_union_of_disjoint hd]; omega
  have hq := selected hp.1 hp.2.2.1 hd ht hf hf' Δ (a:=a*n^s) (by positivity)
  have hy := mul_le_mul_of_nonneg_left (hc _ hu) (sq_nonneg a)
  have heq : a*M = ε := div_mul_cancel₀ _ hm.ne'
  apply le_of_mul_le_mul_left _ (show 0 < 2*a by positivity)
  change _ ≤ a^2*M at hy
  linarith only [hy,hq,h,congrArg (a * ·) heq]

end Twins

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
