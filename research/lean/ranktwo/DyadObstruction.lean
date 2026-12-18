import DyadScales

/-!
# No slow derivative at a high and hereditary loss deficit
-/
namespace Flagship.Containers.Routing.Precision.Dyad
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}
variable {σ θ η ρ θ₀ B₁ U₀ α₀ b₀ x₀ : ℝ} {y₀ : V}
open Real

theorem obstruction (hr : ranked H W 2) (hw : ∀ v, 0 < w v)
    (hm : 100 ≤ M) (hz : 0 < z) (hz' : z ≤ 1/16) (hM : 10000 ≤ M*z^2)
    (ht : M^4/2 ≤ t) (ht' : t ≤ M^4) (hb : log 2 + 4*z ≤ b) (hu : b ≤ t)
    (h : Exposed H W w t b) (hc : Costly H w T) (hT : 0 < T) :
    (1+1/M^2)*T < speed H W w t := by
  have h0 : 1/2 ≤ b := by linarith [log_two_gt_d9]
  have ht0 : 0 < t := by linarith
  have hs := (Profile.safe hr.base ht0.le (fun v _ => hw v)).1
  have ho := no_loops hr.base hw ht0 (by linarith) hu h
  by_contra! hd
  rw [speed_eq hr.base ht0 hw, div_le_iff₀ hs,mul_assoc] at hd
  have ha := floor_le (W:=W) hw ht0.le hc
  obtain ⟨hy,hg⟩ := small_slack hm ht (mul_pos hT hs) ha (whole_le hr ht0 hw) hd
  have hm0 : 0 < M := by linarith
  let rate₀ := z/(100*M)
  have hp : 0 < rate₀ := by unfold rate₀; positivity
  have hp' : rate₀ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have he : 100*M*rate₀=z := by unfold rate₀; field_simp
  have hj := weighted_charge hr ho hw ht0.le hc hp hp' (fun _ hv =>
    degree_ub (M:=M) hr hw (by linarith) ht0 ht' h0 hu h hv)
  exact scales_impossible hM he hy hg (absorb_derivative hm hp he ha
    (weighted_gap hr ho hw ht0.le hc z) (free_ub hw ht0.le hz hz' hb h) hj)

end
end Flagship.Containers.Routing.Precision.Dyad
