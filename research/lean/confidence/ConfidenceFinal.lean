import ConfidenceInduction

/-!
# The nonuniform high-confidence estimate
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

theorem dyadic (hr : ranked H W k) (hw : ∀ v, 0 < w v) (hc : Costly H w T)
    (hh : k ≤ 2^h) (ht : 0 ≤ t) (h₀ : 0 ≤ T) (hu : T ≤ 1/2) :
    survive H W w t ≤ Real.exp (2*h + 13 - t*T) := by
  have h' : ranked H W (2^h) := fun E he =>
    ⟨(hr E he).1,(hr E he).2.1,(hr E he).2.2.trans hh⟩
  by_cases hs : 4 ≤ h
  · refine (climb hw hs ht _ h' T h₀ hu hc).trans (Real.exp_le_exp.mpr ?_)
    unfold burden
    exact sub_le_sub (sub_le_self _ (by positivity)) le_rfl
  refine (rank_only hw (Nat.one_le_pow h 2 (by decide)) ht _ h' T h₀ hu hc).trans
    (Real.exp_le_exp.mpr ?_)
  apply sub_le_sub _ le_rfl
  have hb := Nat.pow_le_pow_right (by decide : 0 < 2) (show h ≤ 3 by omega)
  have hh' : ((2^h:ℕ):ℝ) ≤ 8 := by exact_mod_cast hb
  linarith [Nat.cast_nonneg (α:=ℝ) h]

theorem sharp_tail (hr : ranked H W r) (hw : ∀ v, 0 < w v) (hc : Costly H w T)
    (hr' : 1 ≤ r) (ht : 0 ≤ t) (h₀ : 0 ≤ T) (hu : T ≤ 1/2) :
    survive H W w t ≤ Real.exp (2*Real.logb 2 r + 15 - t*T) := by
  have hh : ((Nat.log 2 r:ℕ):ℝ) ≤ Real.logb 2 r := by
    rw [Real.logb,le_div_iff₀ (Real.log_pos (by norm_num)),←Real.log_pow]
    exact Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.pow_log_le_self 2 (x:=r) (by omega))
  apply le_trans (dyadic hr hw hc (Nat.lt_pow_succ_log_self (by decide : 1 < 2) r).le ht h₀ hu)
  apply Real.exp_le_exp.mpr
  push_cast
  linarith

def threshold (r : ℕ) (ε : ℝ) := 4*Real.logb 2 r + 2*Real.log (1/ε) + 30

theorem confidence (hr : ranked H W r) (hw : ∀ v, 0 < w v)
    (hc : Costly H w (1/2)) (hr' : 1 ≤ r) (ht : 0 ≤ t)
    (he : 0 < ε) (hx : threshold r ε ≤ t) :
    survive H W w t ≤ ε := by
  apply le_trans (sharp_tail hr hw hc hr' ht (by norm_num) le_rfl)
  have h := Real.exp_log he
  refine le_trans (Real.exp_le_exp.mpr ?_) h.le
  unfold threshold at hx
  rw [one_div,Real.log_inv] at hx
  linarith

end
end Flagship.Containers.Routing.Precision
