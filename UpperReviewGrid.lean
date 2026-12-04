import DensityGridUpper
import DensitySparsification

/-! Optimal density when feasibility is required only on products of the
specified grids. The size threshold and polynomial are uniform in both
the row length h and the repetition count t. -/
namespace ExactWidth.GridReview
open Filter Phase3

def Feasible (k : ℕ) (C ε : ℝ) : Prop :=
  ∃ (A : ℝ) (d n₀ : ℕ), 0 < A ∧ ∀ h t : ℕ, 0 < h → 0 < t → n₀ ≤ k*h*t →
    ∃ M : ℕ, DensityRate.Cover (DensityGrid.input t k h) k (k*h*t) C M ∧
     (M : ℝ) ≤ A*(1+((k*h*t:ℕ):ℝ))^d*(2:ℝ)^(ε*((k*h*t:ℕ):ℝ))

noncomputable def density (k : ℕ) (ε : ℝ) : ℝ :=
  sInf {C | 0 ≤ C ∧ Feasible k C ε}

private theorem rate {k h : ℕ} {C ε : ℝ} (hk : 0 < k) (hh : 0 < h)
    (room : 2*(k:ℝ)*C ≤ (h:ℝ)^(k-1)) (feas : Feasible k C ε) :
    Real.logb 2 (DensityCount.base k) ≤ ε*((k:ℝ)*h) := by
  obtain ⟨A,d,n₀,ap,all⟩ := feas
  have hb := (by norm_num : (0:ℝ) < 1).trans (DensityCount.one_lt_base hk)
  have step : Real.logb 2 (DensityCount.base k) ≤ ε*((k*h:ℕ):ℝ) := by
    apply DensityRate.rate_of_finite (p:=d) hb ap
    filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop 1] with t large pos
    obtain ⟨M,cover,cap⟩ := all h t hh (by omega)
      (large.trans (Nat.le_mul_of_pos_left t (Nat.mul_pos hk hh)))
    exact (DensitySparsification.grid_outputs hk hh room cover).trans cap
  simpa using step

private theorem upper {k : ℕ} {ε : ℝ} (hk : 2≤k) (he : 0<ε) :
    Feasible k (max 1 ((Real.logb 2 k/(ε*k))^(k-1))/k) ε := by
  refine ⟨1,0,0,by norm_num,?_⟩
  intro h t _ _ _
  obtain ⟨M,cover,cap⟩ := DensityGridUpper.upper (t:=t) (h:=h) hk he
  exact ⟨M,cover,by simpa using cap⟩

/-- Both inequalities of Theorem 2 for the infimum over grid-only feasible
budgets. Only a fixed width k and a proof that k ≥ 2 are required. -/
theorem manuscript_theorem_two (k : ℕ) (hk : 2 ≤ k) :
    ∃ a b δ : ℝ, 0<a ∧ 0<b ∧ 0<δ ∧ ∀ ε : ℝ, 0<ε → ε≤δ →
      a*(1/ε)^(k-1) ≤ density k ε ∧ density k ε ≤ b*(1/ε)^(k-1) := by
  let K := (k:ℝ)
  have kp : 0 < K := Nat.cast_pos.mpr (by omega)
  let r := Real.logb 2 (DensityCount.base k)
  have rp : 0<r := Real.logb_pos (by norm_num) (DensityCount.one_lt_base (by omega))
  let a := (r/(2*K))^(k-1)/(2*K)
  let b := max 1 ((Real.logb 2 K / K)^(k-1)) / K
  have bp : 0 < b := div_pos (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_left ..)) kp
  refine ⟨a,b,min 1 (r/(2*K)),by dsimp [a]; positivity,bp, lt_min (by norm_num) (by positivity),?_⟩
  intro ε ep es
  have e1 := es.trans (min_le_left ..)
  have small : ε*K ≤ r/2 := by
    have x := (le_div_iff₀ (show 0 < 2*K by positivity)).1 (es.trans (min_le_right ..))
    linarith
  let C := max 1 ((Real.logb 2 K/(ε*K))^(k-1))/K
  have nn : 0 ≤ C := div_nonneg (le_trans (by norm_num : (0:ℝ)≤1) (le_max_left ..)) kp.le
  have ok : C ∈ {x | 0 ≤ x ∧ Feasible k x ε} := ⟨nn,upper hk ep⟩
  refine ⟨le_csInf ⟨C,ok⟩ ?_,(csInf_le (s:={x | 0 ≤ x ∧ Feasible k x ε}) ⟨0,fun x hx => hx.1⟩ ok).trans ?_⟩
  · rintro X ⟨_,fit⟩
    have lo := DensityRate.power_lower hk ep rp small (fun h hp room => rate (by omega) hp room fit)
    change a ≤ X*ε^(k-1) at lo
    rw [div_pow,one_pow,mul_one_div]
    exact (div_le_iff₀ (pow_pos ep _)).2 lo
  · have inv : 1 ≤ 1/ε := (le_div_iff₀ ep).2 (by simpa using e1)
    have m : 1 ≤ (1/ε)^(k-1) := one_le_pow₀ inv
    have cc : Real.logb 2 K / (ε*K) = (Real.logb 2 K/K) * (1/ε) := by ring
    have non : 0 ≤ (1/ε)^(k-1) := by positivity
    have first : 1 ≤ (max 1 ((Real.logb 2 K / K)^(k-1)))*(1/ε)^(k-1) :=
      m.trans (by simpa using mul_le_mul_of_nonneg_right (le_max_left 1 ((Real.logb 2 K/K)^(k-1))) non)
    have second := mul_le_mul_of_nonneg_right (le_max_right 1 ((Real.logb 2 K/K)^(k-1))) non
    dsimp only [C,b]
    rw [cc,mul_pow]
    calc
      _ ≤ (max 1 ((Real.logb 2 K / K)^(k-1))*(1/ε)^(k-1))/K :=
        div_le_div_of_nonneg_right (max_le first second) kp.le
      _ = _ := by ring
end ExactWidth.GridReview
