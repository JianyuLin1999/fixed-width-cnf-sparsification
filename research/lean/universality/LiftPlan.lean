import LiftStock

/-!
# The large remainder argument extends to a power below the linear scale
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


def breakPoint (d : ℕ) := margin d / (exponent d+3*margin d)

theorem breakPoint_range (h : 3 ≤ d) : 0 < breakPoint d ∧ breakPoint d < 1 := by
  have ht := margin_pos h
  have hu : 0 < exponent d := by unfold exponent;positivity
  unfold breakPoint
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

theorem rate_interval (hn : 0 < n) (hx : 0 < α) (he : 0 < η)
    (hh : (Universality.scale n:ℝ) * rate n η ≤ 1)
    (hm : rate n (η/(α+3*η))*n < (m:ℝ)) :
    Universality.scale n * rate m (α+3*η) ≤ rate n (α+η) := by
  have hu : rate m (α+3*η) ≤ rate n (α+η+η) := by
    rw [mul_comm] at hm
    change chunk n (η/(α+3*η)) < (m:ℝ) at hm
    rw [chunk_eq hn] at hm
    unfold rate
    refine le_trans (Real.rpow_le_rpow_of_nonpos (by positivity) hm.le (by linarith :
      -(α+3*η) ≤ 0)) ?_
    rw [←Real.rpow_mul (by positivity),show (1-η/(α+3*η)) * -(α+3*η) = -(α+η+η) by
      field_simp;ring]
  refine (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans ?_
  rw [rate_add hn,mul_comm (rate n (α+η)),←mul_assoc]
  exact mul_le_of_le_one_left (rate_pos hn _).le hh

theorem ready_sublinear (hΔ : 2 ≤ Δ) (hr : 1 ≤ ρ)
    (hprep : Preparatory Δ) (hx : 0 < α) (he : 0 < η)
    (hk : 1/ρ = α+4*η) :
    ∀ᶠ n : ℕ in atTop, LinearReady n Δ ρ (rate n (η/(α+3*η))) (rate n (α+η)) := by
  let p := fun m => rate m (α+3*η)
  have ht := spanning hΔ hr he hprep p (by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    exact ⟨le_of_eq (by unfold p rate;rw [show -1/ρ+η = -(α+3*η) by rw [neg_div,hk];ring]),
      rate_le_one hm (by positivity)⟩)
  obtain ⟨N,hN⟩ := (ht.eventually_le_const (by norm_num : (0:ℝ) < 1/2)).exists_forall_of_atTop
  have hy : η/(α+3*η) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  filter_upwards [(chunk_grows hy).eventually_ge_atTop (N:ℝ),
    (scale_vanish he).eventually_le_const (by norm_num : (0:ℝ) < 1),
    eventually_gt_atTop (0:ℕ)] with n hn hu hn'
  intro m hm _
  have hm' : N < m := by
    have hv := hm
    rw [mul_comm] at hv
    exact_mod_cast hn.trans_lt hv
  exact ⟨p m,(rate_pos (by omega) _).le,rate_le_one (by omega) (by positivity),hN _ hm'.le,
    rate_interval hn' hx he hu hm⟩

theorem sublinear_plan (hΔ : 2 ≤ Δ) (hprep : Preparatory Δ) :
    ∃ D b, ∀ᶠ n in atTop, Plan n (Δ+1) Δ D b (rho (Δ+1))
        (exponent (Δ+1)) (margin (Δ+1)) (rate n (breakPoint (Δ+1))) := by
  have hd : 3 ≤ Δ+1 := by omega
  have hx : 0 < exponent (Δ+1) := by unfold exponent;positivity
  obtain ⟨hl,hu⟩ := breakPoint_range hd
  obtain ⟨D,b,hb⟩ := plan_exists hΔ hprep (by norm_num : (0:ℝ) < 1/2) le_rfl
  refine ⟨D,b,?_⟩
  filter_upwards [hb,(rate_vanish hl).eventually_le_const (by norm_num : (0:ℝ) < 1/2),
    (chunk_grows hu).eventually_ge_atTop ((Δ+1:ℕ):ℝ),
    ready_sublinear hΔ (rho_ge hd) hprep hx (margin_pos hd) (margin_eq _)]
      with n hp ha hh hr
  refine ⟨hp.param,hp.steps,ha,?_,hp.grows,hp.logs,hp.prob,hr⟩
  rw [mul_comm]
  exact (Nat.cast_le.mpr (Nat.mod_lt n (Nat.succ_pos Δ)).le).trans hh


end
end Flagship.Containers.Routing.Universality.Pivot
