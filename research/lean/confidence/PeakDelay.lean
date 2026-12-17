import PeakClimb

/-!
# A cost-proportional loss independent of time
-/
namespace Flagship.Containers.Routing.Precision
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}
variable {γ ρ θ ξ η ζ μ σ : ℝ}

theorem unit_pair (hh : 12 ≤ h) (ht : 0 ≤ t)
    (hw : ∀ v, 0 < w v) (hr : ranked H W (2^h)) (hc : Costly H w T)
    (hp : 0 < T) (hl : T ≤ 1) (hn : 1 ≤ 2^n*T) :
    survive H W w t ≤ Real.exp (-((t-delay h)*T)) := by
  induction n generalizing V T with
  | zero =>
    rw [pow_zero,one_mul] at hn
    exact near_unit hw hr hh hc ht (by linarith) hl
  | succ n ih =>
    rcases le_total 1 (T+T) with hd|hd
    · exact near_unit hw hr hh hc ht (by linarith) hl
    obtain ⟨K,U,f,hf,hk,hh',he⟩ := two_copies hw hr hc t
    have hn' : 1 ≤ 2^n*(T+T) := by rw [pow_succ] at hn;linarith
    have ha := ih hf hk hh' (add_pos hp hp) hd hn'
    rw [he,mul_add,neg_add,Real.exp_add,←pow_two] at ha
    exact (pow_le_pow_iff_left₀ (Profile.safe hr.base ht (fun _ _ => hw _)).1.le
      (Real.exp_pos _).le (by decide : 2 ≠ 0)).mp ha

theorem delay_bound (hh : 12 ≤ h) (ht : 0 ≤ t)
    (hw : ∀ v, 0 < w v) (hr : ranked H W k) (hk : k ≤ 2^h)
    (hc : Costly H w T) (hp : 0 ≤ T) (hl : T ≤ 1) :
    survive H W w t ≤ Real.exp (-((t-delay h)*T)) := by
  have hr' : ranked H W (2^h) :=
    fun E he => ⟨(hr _ he).1,(hr _ he).2.1,(hr _ he).2.2.trans hk⟩
  rcases hp.eq_or_lt with he|he
  · subst T
    simp only [mul_zero,neg_zero,Real.exp_zero]
    apply le_trans _ (Profile.fixed W w t 1).le
    apply Profile.monotone ht (fun v _ => (hw v).le)
    intro X _
    unfold okay;split <;> norm_num
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/T) (by norm_num : (1:ℝ) < 2)
  exact unit_pair hh ht hw hr' hc he hl ((div_lt_iff₀ he).mp hn).le

theorem delay_envelope (hh : 12 ≤ h) (hw : ∀ v, 0 < w v) (hk : k ≤ 2^h)
    (ht : 0 ≤ t) (hb : 1 ≤ b) (hx : x ≤ t/b-delay h) :
    Envelope W w k t b x := by
  intro U _ A hr y hy hu hc
  have hp : 0 < b := by linarith
  rw [←rescale U A w t hp]
  exact (delay_bound hh (div_nonneg ht hp.le) (fun v => mul_pos hp (hw v))
    hr hk hc hy hu).trans (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right hx hy)))

end
end Flagship.Containers.Routing.Precision
