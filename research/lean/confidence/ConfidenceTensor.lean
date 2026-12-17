import ConfidencePair
import ConfidenceCap

/-!
# A relative lower bound uniform down to arbitrarily small prices
-/
namespace Flagship.Containers.Routing.Precision
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {ι : Type*} [DecidableEq ι] {e : V ↪ ι} {z₀ : ι → ℝ} {R : Graph ι}

theorem batch_expense (hm : 1 ≤ M) (ht : 0 ≤ t) (h : ℕ) :
    0 ≤ excess h M t :=
  le_trans (by linarith [scale_lower hm ht]) (initial hm ht h)

theorem doubled (hm : 1 ≤ M) (hu : 0 ≤ u) (ht : u ≤ t)
    (hw : ∀ v, 0 < w v) (hr : ranked H W (2^h)) (hc : Costly H w T)
    (hp : 0 < T) (hl : T ≤ M) (hn : M ≤ 2^n*T) :
    survive H W w u ≤ Real.exp (-((u-2*excess h M t)*T)) := by
  induction n generalizing V T with
  | zero =>
    rw [pow_zero,one_mul] at hn
    apply le_trans (capped hw hm hu ht h _ hr T hp.le hl hc)
    apply Real.exp_le_exp.mpr
    nlinarith [batch_expense hm (hu.trans ht) h]
  | succ n ih =>
    rcases le_total M (T+T) with hd|hd
    · apply le_trans (capped hw hm hu ht h _ hr T hp.le hl hc)
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hd (batch_expense hm (hu.trans ht) h)]
    obtain ⟨K,U,f,hf,hk,hh,he⟩ := two_copies hw hr hc u
    have hn' : M ≤ 2^n*(T+T) := by rw [pow_succ] at hn;linarith
    have hh' := ih hf hk hh (add_pos hp hp) hd hn'
    rw [he,mul_add,neg_add,Real.exp_add,←pow_two] at hh'
    exact (pow_le_pow_iff_left₀ (Profile.safe hr.base hu (fun _ _ => hw _)).1.le
      (Real.exp_pos _).le (by decide : 2 ≠ 0)).mp hh'

theorem relative (hm : 1 ≤ M) (hu : 0 ≤ u) (ht : u ≤ t)
    (hw : ∀ v, 0 < w v) (hr : ranked H W k) (hh : k ≤ 2^h)
    (hc : Costly H w T) (hp : 0 ≤ T) (hl : T ≤ M) :
    survive H W w u ≤ Real.exp (-((u-2*excess h M t)*T)) := by
  have hr' : ranked H W (2^h) :=
    fun E he => ⟨(hr _ he).1,(hr _ he).2.1,(hr _ he).2.2.trans hh⟩
  rcases hp.eq_or_lt with he|he
  · subst T
    simp only [mul_zero,neg_zero,Real.exp_zero]
    apply le_trans _ (Profile.fixed W w u 1).le
    apply Profile.monotone hu (fun v _ => (hw v).le)
    intro X _
    unfold okay;split <;> norm_num
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (M/T) (by norm_num : (1:ℝ) < 2)
  exact doubled hm hu ht hw hr' hc he hl ((div_lt_iff₀ he).mp hn).le

end
end Flagship.Containers.Routing.Precision
