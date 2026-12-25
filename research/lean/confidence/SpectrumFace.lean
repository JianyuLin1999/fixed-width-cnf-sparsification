import SpectrumAccount

/-!
# The three purchases for a single private link
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

def face (p a b c x y z : ℝ) :=
  3*p + a+b+c + a*b+a*c+b*c + 2*(a*x+b*y+c*z)

theorem face_bound (hw : ∀ v, 0 < w v) (hr : ranked H W 3) (hc : Costly H w T)
    (hb : Pure H W w T B) (hd : Pure H W w T D) (hf : Pure H W w T F)
    (hs : Pure H W w T S) (hx : ¬ B ⊆ D ∪ F ∪ S) :
    3 ≤ face (mass w (trio B D F S))
      (mass w (duo F S B D)) (mass w (duo D S B F)) (mass w (duo D F B S))
      (mass w (solo D B F S)) (mass w (solo F B D S)) (mass w (solo S B D F)) := by
  have h₁ := mixed_bound hw hr hc hb hd hf hs hx
  have h₂ := mixed_bound hw hr hc hb hd hs hf (by rwa [union_right_comm])
  have h₃ := mixed_bound hw hr hc hb hf hs hd (by rwa [union_comm _ D,←union_assoc])
  simp only [face,solo,duo,trio,inter_left_comm,inter_comm,
    union_left_comm,union_comm] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

def aggregate (a b c d e f : ℝ) := (a+f)*(b+e) + (a+f)*(c+d) + (b+e)*(c+d)

theorem square_bound (a b c d e f : ℝ) :
    3 * aggregate a b c d e f ≤ (a+b+c+d+e+f)^2 := by
  unfold aggregate
  linarith only [sq_nonneg ((a+f)-(b+e)),sq_nonneg ((a+f)-(c+d)),sq_nonneg ((b+e)-(c+d))]

theorem numerical_bound (hZ : 0 ≤ z) (hu : z ≤ 16/7) :
    3*z + (74/7)*a - 7/3*a^2 - 2*a*z < 12 := by
  rcases le_total (3/2) a with h|h
  · linarith only [sq_nonneg (a-111/49),mul_nonneg (sub_nonneg.mpr h) hZ]
  linarith only [sq_nonneg (a-9/7),
    mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu)]

end
end Flagship.Containers.Routing.Precision.Spectrum
