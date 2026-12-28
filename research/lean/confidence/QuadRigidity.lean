import QuadAxes
import QuadSizes
import QuadCorner

/-!
# Sixteen labels below nine halves form a complete four-cube
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S : Finset I} {p k l : I}
variable {K D E : Finset (Finset I)} {i j r : I} {v₀ : V}
variable {n : ℕ} {u₀ : V}

/-- All sixteen words occur exactly once. Every nonconstant trace is
the complete face obtained by fixing its constant coordinates. -/
theorem Family.four_cube (a : Family W w f T)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i))
    (hs : Separated w f Q) (he : Q.card = 16) (hz : left W w f T Q < 9/2) :
    ∃ K, FaceRows f Q K 4 ∧ (∀ A ∈ K, A.card = 8) ∧
      ∀ R, RowAt f Q R → R = cubeFace Q (octMiss K R) := by
  have h := a.sixteen_trace hw hr hc ho hs he hz
  obtain ⟨K,d,ht⟩ := a.quad_axes ho hs he hz h
  have c : FaceRows f Q K 4 := ⟨d.sides,fun _ h => (d.half _ h).1,
    fun A ha B hb => (d.half A ha).2.trans (d.half B hb).2.symm,fun R hR =>
      ⟨(ht R hR).1.imp_right And.right,(ht R hR).2⟩⟩
  exact ⟨K,c,fun A ha => (d.half A ha).2,fun _ h => c.exact_face h⟩

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
