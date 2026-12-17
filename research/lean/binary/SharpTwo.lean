import BinaryCalibration
import BinaryConverse

/-!
# The two exact leading constants and the joint family of obstructions
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {F G : CNF n} {S U : Set (Assignment n)} {i j : Fin n} {b₁ b₂ : Bool} {c : Clause n}


/-- Uniform in the rate, for each fixed exposed fraction x.
The same heavily covering parent has to satisfy both resource lower bounds. -/
theorem profile (hx : 0 < x) (hx' : x ≤ 1) (ha : 0 < α) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, Resists ε
      ((1-α)*x*(1-x)*scale ε/2) ((1-α)*x*scale ε) := by
  let δ := min (α/4) (1/2)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hh : 1-α < (1-δ)^2 := by
    have hm : δ ≤ α/4 := min_le_left _ _
    nlinarith [sq_nonneg δ]
  filter_upwards [calibrate hx hd hd',scale_top.eventually_gt_atTop 0] with ε he hs
  obtain ⟨h,M,Y,B,hy,hl,hg⟩ := he
  have hp : (1-α)*x*scale ε < (1-δ)*h := by
    calc
      _ < (1-δ)^2*x*scale ε := by gcongr
      _ = (1-δ)*(x*(1-δ)*scale ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hd'.le)
  refine hy.resists hd' hx' ?_ hp hg
  linarith only [mul_le_mul_of_nonneg_left hp.le (sub_nonneg.mpr hx')]

theorem density_lower (ha : 0 < α) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, Resists ε ((1-α)*scale ε/8) ((1-α)*scale ε/2) := by
  filter_upwards [profile (x := 1/2) (by norm_num) (by norm_num) ha] with ε hε
  convert hε using 1 <;> ring

theorem peak_lower (ha : 0 < α) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, Resists ε 0 ((1-α)*scale ε) := by
  filter_upwards [profile (x := 1) (by norm_num) le_rfl ha] with ε hε
  simpa using hε

/-- The two constants hold simultaneously on the upper side. Each
impossibility below allows arbitrary signed overlaps and polynomial slack. -/
theorem sharp (ha : 0 < α) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      PartitionAt ε ((1+α)*scale ε/8) ((1+α)*scale ε) ∧
      ¬ Feasible 2 ε ((1-α)*scale ε/8) ∧
      ¬ PeakAt ε ((1-α)*scale ε) := by
  filter_upwards [upper ha,density_lower ha,peak_lower ha] with ε hu hd hr
  exact ⟨hu,hd.density,hr.peak⟩

end
end Flagship.Binary
