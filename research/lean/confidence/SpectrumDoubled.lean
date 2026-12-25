import SpectrumDiscount
import SpectrumRebate
import ConfidencePair

/-!
# Removing every lower cutoff on the residual price by disjoint copies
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

theorem TimeRange.block (hS : TimeRange r h t ε) (he : t*a = exp (-(t*ε)))
    (hw : ∀ v, 0 < w v) (hr : ranked H W r) (hc : Costly H w ((1+a)*(1+a)*T))
    (hl : 1/4 ≤ T) (hu : T ≤ 1-16*ε) :
    survive H W w (t/(1+a)) ≤ exp (-(t*T)) := by
  have ha := (hS.discount he).1
  have ht := hS.tp
  have hp := polynomial hw hS.level hr hS.dyadic hc (show 0 ≤ t/(1+a) by positivity)
  rw [show t/(1+a)*((1+a)*(1+a)*T) = t*(1+a)*T by field_simp] at hp
  exact hp.trans (hS.absorb he hl hu)

theorem TimeRange.doubling (hS : TimeRange r h t ε) (he : t*a = exp (-(t*ε)))
    (hw : ∀ v, 0 < w v) (hr : ranked H W r) (hc : Costly H w ((1+a)*(1+a)*T))
    (hu : T ≤ 1-16*ε) (hn : 1/4 ≤ 2^n*T) :
    survive H W w (t/(1+a)) ≤ exp (-(t*T)) := by
  induction n generalizing V T with
  | zero =>
    rw [pow_zero,one_mul] at hn
    exact hS.block he hw hr hc hn hu
  | succ n ih =>
    rcases le_total (1/4) T with h|h
    · exact hS.block he hw hr hc h hu
    obtain ⟨K,U,f,hf,hk,hh,hp⟩ := two_copies hw hr hc (t/(1+a))
    rw [←mul_add] at hh
    have hn' : 1/4 ≤ 2^n*(T+T) := by rw [pow_succ] at hn; linarith
    have h₁ := ih hf hk hh (by linarith [hS.tiny]) hn'
    rw [hp,mul_add,neg_add,exp_add,←pow_two] at h₁
    have ha := (hS.discount he).1
    have ht := hS.tp
    exact (pow_le_pow_iff_left₀ (Profile.safe hr.base
      (show 0 ≤ t/(1+a) by positivity) (fun v _ => hw v)).1.le (exp_pos _).le
      (by decide : 2 ≠ 0)).mp h₁

theorem TimeRange.outside_bound (hS : TimeRange r h t ε) (he : t*a = exp (-(t*ε)))
    (hw : ∀ v, 0 < w v) (hr : ranked H W r) (hc : Costly H w T)
    (hg : Best H W w a G) (hu : T ≤ 1-16*ε) :
    survive (outside H (sites G W)) (W \ sites G W) w t ≤
      exp (-(t*max 0 (T-mass w (sites G W)))) := by
  let S := sites G W
  have ha := (hS.discount he).1
  have ht := hS.tp
  by_cases hs : T ≤ mass w S
  · rw [max_eq_left (sub_nonpos.mpr hs),mul_zero,neg_zero,exp_zero]
    refine le_trans ?_ (Profile.fixed (W \ S) w t 1).le
    apply Profile.monotone ht.le (fun v _ => (hw v).le)
    intro X _
    unfold okay
    split <;> norm_num
  have hx : 0 < T - mass w S := sub_pos.mpr (lt_of_not_ge hs)
  rw [max_eq_right hx.le,←rescale _ _ _ _ (show 0 < 1+a by positivity)]
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/4/(T-mass w S)) (by norm_num : (1:ℝ) < 2)
  exact hS.doubling he (fun v => mul_pos (by positivity) (hw v)) (outside_rank hr S)
    (remainder_scale hw hr hc hg ha.le le_rfl)
    ((sub_le_self _ (mass_nn hw _)).trans hu) ((div_lt_iff₀ hx).mp hn).le

end
end Flagship.Containers.Routing.Precision.Spectrum
