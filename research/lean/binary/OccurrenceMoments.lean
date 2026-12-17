import AggregateLimit

/-!
# Sharp constants for all fixed positive real moments
-/
namespace Flagship.Binary.Paper
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {F G : CNF n} {S U : Set (Assignment n)} {i j : Fin n} {b₁ b₂ : Bool} {c : Clause n}


variable {f : Meter} {φ : ℝ → ℝ}

theorem power_tariff (hp : 0 < p) : Tariff (fun x : ℝ => x ^ p) :=
  ⟨Real.continuous_rpow_const hp.le, Real.zero_rpow hp.ne',
    fun _ ha _ _ h => Real.rpow_le_rpow ha h hp.le⟩

theorem power_bound (hp : 0 < p) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    (1-x)*x^p ≤ (1-p/(1+p))*(p/(1+p))^p := by
  let a := p/(1+p)
  let b := 1/(1+p)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hw : a+b = 1 := by unfold a b; field_simp; ring
  have hu : a*(1+p) = p := div_mul_cancel₀ p (by positivity)
  have hv : b*(1+p) = 1 := div_mul_cancel₀ 1 (by positivity)
  have hz := sub_nonneg.mpr hx.2
  have hx' := hx.1
  have h := Real.geom_mean_le_arith_mean2_weighted ha.le hb.le
    (div_nonneg hx' ha.le) (div_nonneg hz hb.le) hw
  rw [mul_div_cancel₀ _ ha.ne',mul_div_cancel₀ _ hb.ne',add_sub_cancel] at h
  have he := Real.rpow_le_rpow (by positivity) h (by positivity : (0:ℝ) ≤ 1+p)
  rw [Real.mul_rpow (by positivity) (by positivity),
    ←Real.rpow_mul (by positivity),←Real.rpow_mul (by positivity),hu,hv,
    Real.rpow_one,Real.one_rpow,Real.div_rpow hx' ha.le,div_mul_div_comm,
    div_le_iff₀ (by positivity)] at he
  change _ ≤ (1-a)*a^p
  rw [show 1-a = b by linarith]
  linarith only [he]

theorem moments (hf : Admissible f) (hp : 0 < p) :
    Tendsto (charge f (fun z : ℝ => z ^ p)) (𝓝[>] 0)
      (𝓝 (1/(1+p) * (p/(1+p))^p)) := by
  have hx : p/(1+p) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  have hm : IsMaxOn (profileCost (fun z : ℝ => z ^ p)) (Set.Icc 0 1) (p/(1+p)) :=
    fun _ hy => power_bound hp hy
  have h := aggregate_limit hf (power_tariff hp) hx hm
  unfold profileCost at h
  rw [show 1-p/(1+p) = 1/(1+p) by field_simp;ring] at h
  exact h

end
end Flagship.Binary.Paper
