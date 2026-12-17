import PivotLinear

/-!
# Choosing all fixed parameters before sampling the host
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


def exponent (d : ℕ) := 2/(d:ℝ)
def margin (d : ℕ) := (1/rho d - exponent d)/4

theorem rho_ge (hd : 3 ≤ d) : 1 ≤ rho d := by
  have h : 3 ≤ (d:ℝ) := by exact_mod_cast hd
  unfold rho
  field_simp
  nlinarith

theorem margin_pos (hd : 3 ≤ d) : 0 < margin d := by
  have h : 0 < rho d := by linarith [rho_ge hd]
  have h' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have ht : exponent d < 1/rho d := by
    rw [exponent,div_lt_div_iff₀ h' h,rho]
    linarith [show 0 < 1/(2*(d:ℝ)) by positivity]
  unfold margin
  exact div_pos (sub_pos.mpr ht) (by norm_num)

theorem margin_eq (d : ℕ) : 1/rho d = exponent d + 4*margin d := by
  unfold margin
  ring

theorem plan_exists (hΔ : 2 ≤ Δ) (hprep : Preparatory Δ)
    (ha : 0 < a) (ha' : a ≤ 1/2) :
    ∃ D b, ∀ᶠ n in atTop, Plan n (Δ+1) Δ D b (rho (Δ+1))
        (exponent (Δ+1)) (margin (Δ+1)) a := by
  let d := Δ+1
  let η := margin d
  have hd : 3 ≤ d := by unfold d;omega
  have he : 0 < η := margin_pos hd
  have hx : 0 < exponent d := by unfold exponent;positivity
  obtain ⟨D,hD⟩ := exists_nat_gt (2 / η)
  have hD' : 0 < D := Nat.cast_pos.mp ((by positivity : 0 < 2/η).trans hD)
  obtain ⟨b,hb⟩ := exists_nat_gt (max 2 (96*breadth Δ D))
  obtain ⟨hb₁,hb₂⟩ := max_lt_iff.mp hb
  have hb' : 2 < b := by exact_mod_cast hb₁
  have h₀ := budget_pos (show 0 < b by omega) (show 0 < d by omega)
  have ht := (rate_vanish he).const_mul (overhead Δ)
  rw [mul_zero] at ht
  have hy : 0 < η/6 := by positivity
  refine ⟨D,b,?_⟩
  filter_upwards [ht.eventually_le_const (show 0 < budget b d/2 by positivity),
    (poly_grows ha).eventually_ge_atTop (d:ℝ),(factor_grows hy).eventually_ge_atTop (d:ℝ),
    scale_eventually hy,eventually_gt_atTop (0:ℕ),
    ready_linear hΔ (rho_ge hd) hprep ha hx he (margin_eq d)] with n h₁ h₂ h₃ h₄ hn h₅
  exact ⟨⟨by omega,by omega,hb₂.le,hD',((div_lt_iff₀ he).mp hD).le,
      lt_of_lt_of_le (by norm_num) (rho_ge hd),margin_eq d,h₁⟩,
    hb'.le,ha',(Nat.cast_le.mpr (Nat.mod_lt n (show 0 < d by omega)).le).trans h₂,
    h₃,h₄,rate_le_one hn (add_pos hx he).le,h₅⟩

end
end Flagship.Containers.Routing.Universality.Pivot
