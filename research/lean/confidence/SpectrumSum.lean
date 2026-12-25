import SpectrumFace

/-!
# Summing the twelve link tests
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

variable {a b c d e f x y z u i j k l : ℝ}

set_option maxHeartbeats 800000 in
theorem sum_faces
    (ha : 0 ≤ a ∧ a ≤ 4/7) (hb : 0 ≤ b ∧ b ≤ 4/7)
    (hc : 0 ≤ c ∧ c ≤ 4/7) (hd : 0 ≤ d ∧ d ≤ 4/7)
    (he : 0 ≤ e ∧ e ≤ 4/7) (hf : 0 ≤ f ∧ f ≤ 4/7)
    (hi : 0 ≤ i ∧ i ≤ 4/7) (hj : 0 ≤ j ∧ j ≤ 4/7)
    (hk : 0 ≤ k ∧ k ≤ 4/7) (hl : 0 ≤ l ∧ l ≤ 4/7)
    (hx : x+a+b+c+j+k+l ≤ 11/7) (hy : y+a+d+e+i+k+l ≤ 11/7)
    (hz : z+b+d+f+i+j+l ≤ 11/7) (hu : u+c+e+f+i+j+k ≤ 11/7)
    (hi' : 3 ≤ face i f e d y z u) (hj' : 3 ≤ face j f c b x z u)
    (hk' : 3 ≤ face k e c a x y u) (hl' : 3 ≤ face l d b a x y z) : False := by
  let A := a+b+c+d+e+f
  let Z := i+j+k+l
  let Q := aggregate a b c d e f
  have h₁ : 12 ≤ 3*Z+(2+4*(11/7))*A-4*A^2 +
      4*(a^2+b^2+c^2+d^2+e^2+f^2) + 5*Q - 2*A*Z := by
    unfold face at hi' hj' hk' hl'
    unfold A Z Q aggregate
    linarith only [hi',hj',hk',hl',
      mul_le_mul_of_nonneg_right hx (show 0 ≤ d+e+f by linarith),
      mul_le_mul_of_nonneg_right hy (show 0 ≤ b+c+f by linarith),
      mul_le_mul_of_nonneg_right hz (show 0 ≤ a+c+e by linarith),
      mul_le_mul_of_nonneg_right hu (show 0 ≤ a+b+d by linarith),
      mul_nonneg hi.1 (show 0 ≤ a+b+c by linarith),
      mul_nonneg hj.1 (show 0 ≤ a+d+e by linarith),
      mul_nonneg hk.1 (show 0 ≤ b+d+f by linarith),
      mul_nonneg hl.1 (show 0 ≤ c+e+f by linarith)]
  have h₂ : a^2+b^2+c^2+d^2+e^2+f^2 ≤ 4/7*A := by
    unfold A
    linarith only [mul_le_mul_of_nonneg_left ha.2 ha.1,
      mul_le_mul_of_nonneg_left hb.2 hb.1,mul_le_mul_of_nonneg_left hc.2 hc.1,
      mul_le_mul_of_nonneg_left hd.2 hd.1,mul_le_mul_of_nonneg_left he.2 he.1,
      mul_le_mul_of_nonneg_left hf.2 hf.1]
  have h₃ : 3*Q ≤ A^2 := square_bound _ _ _ _ _ _
  have h₄ := numerical_bound (a:=A) (z:=Z) (by unfold Z; linarith) (by unfold Z; linarith)
  linarith only [h₁,h₂,h₃,h₄]

end
end Flagship.Containers.Routing.Precision.Spectrum
