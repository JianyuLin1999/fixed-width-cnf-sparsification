import ConfidenceBudget

/-!
# Integrating the lower bound on the rate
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

theorem rate_lower (hr : ranked H W k) (hw : ∀ v, 0 < w v) (hc : Costly H w T)
    (ht : 0 < t) (hd : (k:ℝ)/2 ≤ t) :
    (1-(k:ℝ)/2/t) * T ≤ speed H W w t := by
  have hw₀ (v) (_ : v ∈ W) := hw v
  have hw₁ (v) (_ : v ∈ W) := (hw v).le
  have h₁ := Profile.monotone ht.le hw₁ (fun Z hz => tangent hr ht hw₀ hz)
  rw [Profile.times,←Profile.weighted hr.base ht hw₀] at h₁
  rw [speed,le_div_iff₀ (Profile.safe hr.base ht.le hw₀).1,mul_assoc]
  apply le_trans _ h₁
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ((div_le_one ht).mpr hd))
  rw [survive,←Profile.times]
  apply Profile.monotone ht.le hw₁
  intro X _
  by_cases hl : Legal H X
  · simpa only [okay,if_pos hl,mul_one,one_mul] using hc _ (to_hits (residual_cover hl))
  simp [okay,hl]

def curve (k : ℕ) (T t : ℝ) :=
  (t - k/2 - k/2*(Real.log t - Real.log (k/2))) * T

theorem integrated (hr : ranked H W k) (hw : ∀ v, 0 < w v) (hc : Costly H w T)
    (hk : 1 ≤ k) (ht : (k:ℝ)/2 ≤ t) :
    curve k T t ≤ Dloss H W w t := by
  let F (x : ℝ) := Dloss H W w x - curve k T x
  let F' (x : ℝ) := speed H W w x - (1-(k:ℝ)/2/x)*T
  have hk' : 0 < (k:ℝ)/2 := by have : 0 < k := hk;positivity
  have hh (x) (hx : 0 < x) : HasDerivAt F (F' x) x := by
    have ha := (((hasDerivAt_id' x).sub_const ((k:ℝ)/2)).sub
      (((Real.hasDerivAt_log hx.ne').sub_const (Real.log ((k:ℝ)/2))).const_mul ((k:ℝ)/2))).mul_const T
    refine ((Profile.derivative hr.base hx (fun v _ => hw v)).sub ha).congr_deriv ?_
    unfold F'
    simp [div_eq_mul_inv]
  have hm : MonotoneOn F (Set.Ici ((k:ℝ)/2)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=F') (convex_Ici _)
    · exact fun x hx => (hh x (hk'.trans_le hx)).continuousAt.continuousWithinAt
    · exact fun x hx => (hh x (hk'.trans_le (interior_subset hx))).hasDerivWithinAt
    · exact fun x hx => sub_nonneg.mpr (rate_lower hr hw hc
        (hk'.trans_le (interior_subset hx)) (interior_subset hx))
  have h := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have ha := (Profile.safe hr.base hk'.le (fun v _ => hw v)).2
  have he : curve k T ((k:ℝ)/2) = 0 := by simp [curve]
  unfold F at h
  linarith

end
end Flagship.Containers.Routing.Precision
