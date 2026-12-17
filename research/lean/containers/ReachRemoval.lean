import ReachHoles
import RootLoss

/-!
# Converting a small conditional mean into log avoidance after thinning
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

namespace Sprinkle
variable {f g₀ : Finset V → ℝ} {L K M : ℕ}

open Universality.Pivot
namespace Reach



omit [DecidableEq V] in
theorem survival_anti (A : Graph V) : Antitone (okay A) := by
  intro X Y h
  by_cases he : Legal A Y
  · simp [okay,he,he.mono h]
  simp only [okay,if_neg he]
  split <;> norm_num

theorem removal (ht : 0 ≤ t) (hx : Legal H X) (ha : Based A W)
    (hb : 0 ≤ β) (hu : 0 ≤ u) (hh : chance u ≤ chance t * chance β)
    (hc : loadSum A H W t X ≤ x * Z H W t X) :
    D A W u ∅ ≤ D H W t X + β*x := by
  have h₁ := damp_lower ht hb (fun E he => (ha E he).2) hc
  have h₂ := law_mono (W:=W) ht fun Y _ => damp_thin ha hb Y
  rw [law_thin (Shadow.joint_exact ht β)] at h₂
  have h₃ := coin_decreasing (chance_nn hu) hh
    (sub_nonneg.mp (Shadow.joint_ok ht β).le) (survival_anti A) W
  rw [←Shadow.joint_exact ht β,coin_intensity,coin_intensity] at h₃
  have h₄ := Real.log_le_log (mul_pos (Real.exp_pos _) (Z_pos ht hx W))
    (h₁.trans (h₂.trans h₃))
  rw [Real.log_mul (Real.exp_pos _).ne' (Z_pos ht hx W).ne',Real.log_exp] at h₄
  have he : Z A W u ∅ = law W u (okay A) := by simp [Z]
  rw [D,D,he]
  linarith

theorem thinning_rate (hz : 1 ≤ z) (ht : t ≤ 1)
    (ha : 0 ≤ a) (he : u+a = t) (hs : t ≤ z*a) :
    chance u ≤ chance t * chance (4*z) := by
  have hz₀ : 0 < z := by linarith
  have hx : chance t ≤ t := by unfold chance;linarith [Real.add_one_le_exp (-t)]
  have hw : Real.exp (-t) ≥ 1/4 := by
    rw [Real.exp_neg,ge_iff_le,le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    have h := Real.exp_le_exp.mpr ht
    norm_num
    linarith [Real.exp_one_lt_d9]
  have h1 : chance t - chance u ≥ a/4 := by
    unfold chance
    rw [show -u = -t + a by linarith, Real.exp_add]
    linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp a) (Real.exp_pos (-t)).le,
      mul_le_mul_of_nonneg_right hw ha]
  have h2 : chance t * Real.exp (-(4*z)) ≤ a/4 := by
    rw [Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (4*z)) ha]
  change chance u ≤ chance t * (1-Real.exp (-(4*z)))
  linarith


end Reach
end Sprinkle

end
end Flagship.Containers.Routing
