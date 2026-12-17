import PeakLimit

/-!
# The change in worst failure at the confidence threshold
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

open Filter

def shiftScale (b L : ℝ) := Real.exp (-((b-1)*L))
def nearTime (a b L : ℝ) := b*L + a*shiftScale b L

theorem vanishing (hb : 1 < b) : Tendsto (shiftScale b) atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_id.const_mul_atTop (sub_pos.mpr hb)))

theorem first_order (hb : 1 < b) (a T : ℝ) :
    Tendsto (fun L => (shiftScale b L)⁻¹ * (Real.exp (-(a*T)*shiftScale b L) - 1))
      atTop (nhds (-(a*T))) := by
  have hd := ((hasDerivAt_id' (0:ℝ)).const_mul (-(a*T))).exp
  have hl := hasDerivAt_iff_tendsto_slope_zero.mp hd
  simp only [smul_eq_mul,zero_add,mul_zero,Real.exp_zero,one_mul,mul_one] at hl
  have hm : Tendsto (shiftScale b) atTop (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_iff.mpr ⟨vanishing hb,Eventually.of_forall
      (fun L => (Real.exp_pos (-((b-1)*L))).ne')⟩
  exact hl.comp hm

theorem split_window (f : ℝ → ℝ) (he : b*T = 1) (a L : ℝ) :
    Real.exp (b*L) * (f (nearTime a b L) - Real.exp (-L)) =
    Real.exp (-(a*shiftScale b L)) *
      (Real.exp (nearTime a b L)*(f (nearTime a b L)-Real.exp (-(nearTime a b L*T)))) +
    (shiftScale b L)⁻¹ * (Real.exp (-(a*T)*shiftScale b L) - 1) := by
  have hh : Real.exp (-(a*shiftScale b L))*Real.exp (nearTime a b L) = Real.exp (b*L) := by
    rw [←Real.exp_add]
    unfold nearTime
    ring_nf
  have hu : Real.exp (-(nearTime a b L*T)) =
      Real.exp (-L)*Real.exp (-(a*T)*shiftScale b L) := by
    rw [←Real.exp_add]
    congr 1
    unfold nearTime
    linarith [congrArg (fun x : ℝ => x*L) he]
  have hy : (shiftScale b L)⁻¹ = Real.exp (b*L)*Real.exp (-L) := by
    rw [shiftScale,←Real.exp_neg,←Real.exp_add]
    ring_nf
  rw [←mul_assoc,hh,hu,hy]
  ring

theorem invert (i : ℕ) (hb : 1 < b) (hT : 0 < T) (hu : T < 1) (he : b*T = 1)
    (strict : Bool) (a : ℝ) :
    Tendsto (fun L => Real.exp (b*L)*(worst (i+1) T (nearTime a b L) strict - Real.exp (-L)))
      atTop (nhds (i-a*T)) := by
  have hv := (vanishing hb).const_mul a
  have ht : Tendsto (nearTime a b) atTop atTop :=
    (tendsto_id.const_mul_atTop (show 0 < b by linarith)).atTop_add hv
  have ha := (coefficient i hT hu.le (strict:=strict) (fun _ => hu)).comp ht
  have hx := ((Real.continuous_exp.tendsto _).comp hv.neg).mul ha
  have hy := hx.add (first_order hb a T)
  simp only [mul_zero,neg_zero,Real.exp_zero,one_mul,←sub_eq_add_neg] at hy
  simp only [split_window (fun t => worst (i+1) T t strict) he]
  exact hy

end
end Flagship.Containers.Routing.Precision
