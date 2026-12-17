import PeakLinear

/-!
# An all-time bound for each cap between one half and one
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

theorem per_cap (hw : ∀ v, 0 < w v) (hh : 12 ≤ h) (hm : 1/2 ≤ M) (hm' : M ≤ 1)
    (ht : 0 ≤ t) : Valid W w (2^h) M (scaled h M) t := by
  induction h,hh using Nat.le_induction generalizing t with
  | base =>
    rcases le_total (horizonCut 12) t with hu|hu
    · exact extended hw le_rfl hm hm' hu
    intro H hr T hT h₁ hc
    refine (capped hw le_rfl ht hu 12 _ hr T hT (h₁.trans hm') hc).trans (Real.exp_le_exp.mpr ?_)
    norm_num [scaled,margin,offset]
    linarith
  | succ h hh ih =>
    have hi : 12 ≤ h+1 := by omega
    have ha := interval_bounds hi
    have hb := scaled_min hi hm
    have hu := mul_le_of_le_one_right (show 0 ≤ interval (h+1) by linarith [ha.1]) hm'
    exact retry hw (a:=interval (h+1)) (z:=horizonCut (h+1)) (by linarith [ha.1])
      (by linarith [ha.2.1,Nat.cast_nonneg (α:=ℝ) (h+1)]) (by linarith) (fun u hu => ih hu)
      (fun _ _ hu => extended hw hi hm hm' hu) (fun _ h₀ hu => scaled_tax hi hm' h₀ hu) ht

def delay (h : ℕ) : ℝ := 4*h + 2*offset

theorem delay_min (h : ℕ) : 1 ≤ delay h := by
  unfold delay
  linarith [offset_min,Nat.cast_nonneg (α:=ℝ) h]

theorem near_unit (hw : ∀ v, 0 < w v) (hr : ranked H W (2^h)) (hh : 12 ≤ h)
    (hc : Costly H w T) (ht : 0 ≤ t) (hm : 1/2 ≤ T) (hm' : T ≤ 1) :
    survive H W w t ≤ Real.exp (-((t-delay h)*T)) := by
  refine (per_cap hw hh hm hm' ht H hr T (by linarith) le_rfl hc).trans ?_
  apply Real.exp_le_exp.mpr
  unfold scaled margin delay
  linarith [mul_le_mul_of_nonneg_right hm (show 0 ≤ offset by linarith [offset_min]),
    show 0 ≤ (768*(h:ℝ)+1544)/2^h by positivity]

end
end Flagship.Containers.Routing.Precision
