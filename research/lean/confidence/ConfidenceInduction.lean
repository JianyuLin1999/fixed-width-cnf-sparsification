import ConfidenceStep
import ConfidenceAllowance
import ConfidenceBoost

/-!
# Nested induction on rank and available time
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

omit [DecidableEq V] in
theorem trivial (hw : ∀ v, 0 < w v) (ht : 0 ≤ t) (h : t*M ≤ C) :
    Valid W w k M C t := by
  intro H hr T _ hu _
  have hs := Profile.safe hr.base ht (fun v _ => hw v)
  rw [← Real.log_le_iff_le_exp hs.1]
  have hd := hs.2
  unfold Dloss at hd
  linarith [mul_le_mul_of_nonneg_left hu ht]

theorem retry (hw : ∀ v, 0 < w v) (ha : 1 ≤ a) (hb : a*M ≤ C) (hm : 0 ≤ M)
    (small : ∀ u : ℝ, 0 ≤ u → Valid W w d M B₀ u)
    (long : ∀ u : ℝ, 0 ≤ u → z ≤ u → Valid W w k M C u)
    (charge : ∀ u : ℝ, 0 ≤ u → u ≤ z →
      Real.exp (a*M) * (Real.exp (B₀-C) + u * ((2:ℝ)^k/a^(d+1))) ≤ 1)
    (ht : 0 ≤ t) : Valid W w k M C t := by
  obtain ⟨n,hn⟩ := exists_nat_ge t
  induction n generalizing t with
  | zero =>
    apply trivial hw ht
    exact le_trans (mul_le_mul_of_nonneg_right (by norm_num at hn;linarith : t ≤ a) hm) hb
  | succ n ih =>
    rcases le_total z t with hu|hu
    · exact long t ht hu
    rcases le_total t a with hs|hs
    · exact trivial hw ht ((mul_le_mul_of_nonneg_right hs hm).trans hb)
    push_cast at hn
    exact step hw ha hs (ih (sub_nonneg.mpr hs) (by linarith))
      (small _ (sub_nonneg.mpr hs)) (charge t ht hu)

theorem rank_only (hw : ∀ v, 0 < w v) (hk : 1 ≤ k) (ht : 0 ≤ t) :
    Valid W w k (1/2) k t := by
  intro H hr T h₀ hu hc
  rcases le_total t (9*(k:ℝ)) with h|h
  · exact (transient hr hw hc hk ht h h₀).trans
      (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) k]))
  exact (large_time hr hw hc hk h hu).trans (Real.exp_le_exp.mpr
    (by linarith [show (1:ℝ) ≤ k by exact_mod_cast hk]))

theorem climb (hw : ∀ v, 0 < w v) (hh : 4 ≤ h) (ht : 0 ≤ t) :
    Valid W w (2^h) (1/2) (burden h) t := by
  induction h,hh using Nat.le_induction generalizing t with
  | base =>
    rw [show burden 4 = ((2^4:ℕ):ℝ) by norm_num [burden]]
    exact rank_only hw (by norm_num) ht
  | succ h hh ih =>
    have h₅ : 5 ≤ h+1 := by omega
    have hb := burden_lower (h:=h+1) (by omega)
    have hl := batch_bounds h₅
    refine retry hw (a:=batch (h+1)) (z:=9*2^(h+1)) (by linarith [hl.1])
      (by linarith [hl.2.1]) (by norm_num) (fun u hu => ih hu) ?_ (fun u => time_budget h₅ (t:=u)) ht
    intro u _ h₀ H hr T _ hu hc
    have hn : 1 ≤ (2:ℕ)^(h+1) := Nat.one_le_pow _ 2 (by decide)
    have hd : 9*((2^(h+1):ℕ):ℝ) ≤ u := by simpa using h₀
    exact (large_time hr hw hc hn hd hu).trans (Real.exp_le_exp.mpr (by linarith))

end
end Flagship.Containers.Routing.Precision
