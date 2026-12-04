import KScale

/-! Interpolate the single-output coverage fraction itself before summing covers. -/
namespace FixedWidthKernel.Scale
open Filter

theorem fraction_interpolation (k : ℕ) (hk : 2≤k) :
    ∃ c : ℝ, 0<c ∧ ∀ m : ℕ, ∀ᶠ C : ℝ in atTop,
      ∃ u : ℕ, m≤u ∧ C≤(budget k u:ℝ) ∧
        ∀ t : ℕ, ((k:ℝ)/(((k-1:ℕ):ℝ)*u))^((t:ℝ)/(24*k)) ≤
          Real.exp (-(c*(t*(height k u:ℝ))*Real.log C / C^(1/((k-1:ℕ):ℝ)))) := by
  obtain ⟨B,b,B0,b0,interp⟩:=interpolation k hk
  have k0 : 0<(k:ℝ) := by exact_mod_cast (by omega : 0<k)
  let e := k-1
  have ep : 0<e := by dsimp [e];omega
  let c := b/(B*(24*(k:ℝ)))
  have cp : 0<c := by dsimp [c];positivity
  refine ⟨c,cp,?_⟩
  intro m
  filter_upwards [interp (max m 2),eventually_ge_atTop (1:ℝ)] with C chosen C1
  obtain ⟨u,um,bud,hb,lb⟩:=chosen
  have u0 : 0<(u:ℝ) := by exact_mod_cast (show 0<u by omega)
  have C0 : 0<C := by linarith
  let X := C^(1/(e:ℝ))
  have xp : 0<X := by dsimp [X];positivity
  let v := (e:ℝ)*u/k
  have vp : 0<v := by dsimp [v];positivity
  have logC := Real.log_nonneg C1
  change b*Real.log C≤Real.log v at lb
  change (height k u:ℝ)≤B*X at hb
  have scaled : c*(height k u:ℝ)*Real.log C / X ≤ Real.log v/(24*k) := by
    apply (div_le_div_iff₀ xp (show 0<24*(k:ℝ) by positivity)).2
    have f : c*(24*(k:ℝ))*B=b := by dsimp [c];field_simp
    calc
      _ = (c*(24*k))*(height k u:ℝ)*Real.log C := by ring
      _ ≤ (c*(24*k))*(B*X)*Real.log C := by gcongr
      _ = b*Real.log C*X := by rw [←f];ring
      _ ≤ Real.log v*X := mul_le_mul_of_nonneg_right lb xp.le
  refine ⟨u,by omega,bud,?_⟩
  intro t
  have inv : (k:ℝ)/((e:ℝ)*u)=v⁻¹ := by dsimp [v];rw [inv_div]
  change ((k:ℝ)/((e:ℝ)*u))^((t:ℝ)/(24*k)) ≤ Real.exp (-(c*(t*(height k u:ℝ))*Real.log C / X))
  rw [inv,Real.rpow_def_of_pos (inv_pos.mpr vp),Real.log_inv]
  apply Real.exp_le_exp.mpr
  have ls := mul_le_mul_of_nonneg_left scaled (show 0≤(t:ℝ) by positivity)
  calc
    _ = -((t:ℝ)*(Real.log v/(24*k))) := by ring
    _ ≤ -((t:ℝ)*(c*(height k u:ℝ)*Real.log C/X)) := neg_le_neg ls
    _ = _ := by ring
end FixedWidthKernel.Scale
