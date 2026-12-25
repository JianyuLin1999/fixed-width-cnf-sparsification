import SpectrumGrid
import SpectrumRate
import SpectrumLower

/-!
# An explicit finite size bound for feasible tables
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

open Filter Topology

omit [DecidableEq V] in
theorem raise (hw : ∀ v, 0 ≤ w v) (hc : Costly H w T) (hq : 0 ≤ q) :
    Costly H (fun v => w v + q) T := by
  intro G hg
  exact (hc G hg).trans (sum_le_sum fun _ _ =>
    prod_le_prod (fun v _ => hw v) (fun _ _ => le_add_of_nonneg_right hq))

theorem rate_closed (hw : ∀ v, 0 ≤ w v) (hr : ranked H W r)
    (hc : Costly H w T) (hT : 0 ≤ T) (he : 0 < ε) (ht : 0 < t)
    (hl : onset r T ε ≤ t) :
    survive H W w t ≤ exp (-(t*(T-ε))) := by
  have h : Continuous (fun x : ℝ => survive H W (fun v => w v + x) t) :=
    (continuous_survive H W t).comp (by fun_prop)
  have := nhdsWithin_Ioi_neBot (le_refl (0:ℝ))
  have he' := h.continuousWithinAt (x:=0) (s:=Set.Ioi 0) |>.tendsto
  simp only [add_zero] at he'
  refine le_of_tendsto he' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  exact rate (fun v => add_pos_of_nonneg_of_pos (hw v) hx') hr (raise hw hc hx'.le)
    hT he ht hl

theorem size_bound (hn : Feasible r T n) (hT : 0 ≤ T)
    (ht : 128 ≤ t) (hl : onset r T (1/8) ≤ t) : n < ⌈2 * exp (t/8)⌉₊ := by
  let m := ⌈2 * exp (t/8)⌉₊
  let a := exp (t/8)
  have ha : 17 ≤ a := by unfold a; linarith [add_one_le_exp (t/8)]
  have hm : 2*a ≤ (m:ℝ) := Nat.le_ceil _
  have hm' : (m:ℝ) ≤ 3*a := by
    have h : (m:ℝ) < 2*a + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  by_contra! h
  obtain ⟨u,hw,hf,hs,hp⟩ := hn
  have hp' := rate_closed hw (model_rank r n) hp hT (by norm_num : (0:ℝ) < 1/8)
    (by linarith) hl
  have h₁ : exp (t*T) * survive (model r n) univ u t ≤ a := by
    refine (mul_le_mul_of_nonneg_left hp' (exp_pos _).le).trans ?_
    rw [←exp_add]
    exact exp_le_exp.mpr (by linarith)
  have h₂ : (m:ℝ)^2 * exp (-(t/4)) ≤ 9 := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (Nat.cast_nonneg m) hm' 2) (exp_pos _).le).trans ?_
    rw [mul_pow,mul_assoc,show a^2 * exp (-(t/4)) = 1 by
      unfold a; rw [sq,←exp_add,←exp_add,show t/8+t/8+-(t/4) = 0 by ring,exp_zero]]
    norm_num
  have h₃ := column_lower hw (by linarith : 0 ≤ t) hf hs (show m ≤ n from h) r
  linarith

end
end Flagship.Containers.Routing.Precision.Spectrum
