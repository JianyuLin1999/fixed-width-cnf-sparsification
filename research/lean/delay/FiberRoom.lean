import FiberDiscount

/-!
# Remaining time for a forced vertex on either side
-/
namespace Flagship.Containers.Routing.Fibers
open Finset Function Fragments Real
open Vertex
open Erasure (IdealOn Inside)
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w M T u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

theorem private_pin (hq : 0 < q) (hh : Erasure.scale r*q ≤ p)
    (hη : 0 < η) (hu : η ≤ 1/2) (hy : 0 < y) (hpy : y ≤ p) :
    (5/8-3*η/16)*(η*y) ≤
      3*(p-(Nat.clog 2 r : ℝ)*Erasure.draw q)/4-p/8 := by
  have hm := Erasure.span_start hq hh
  unfold Erasure.Span at hm
  have h₁ := mul_le_mul_of_nonneg_right hu hy.le
  have h₂ := mul_pos hη (mul_pos hη hy)
  linarith only [hm,h₁,h₂,hpy,hy]

theorem shared_pin (hq : 0 < q) (hh : Erasure.scale r*q ≤ p)
    (hη : 0 < η) (hl : η^4*p ≤ y) :
    Erasure.roomLeft y y (η^5*q) η (Nat.clog 2 r) ∧
    (5/8-3*η/16)*y ≤
      3*(y-(Nat.clog 2 r : ℝ)*Erasure.draw (η^5*q))/4-y/8 := by
  have hd : Erasure.scale r*(η^5*q) ≤ y*η := by
    calc
      _ = η^5*(Erasure.scale r*q) := by ring
      _ ≤ η^5*p := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = η^4*p*η := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hl hη.le
  have hm := Erasure.room_start (by positivity : 0 < η^5*q) hd
  refine ⟨hm,?_⟩
  unfold Erasure.roomLeft at hm
  linarith only [hm]

theorem full_room (A : Finset V) (hp : 0 < p) (hp' : p < 1) (hy : 0 < y) (hpy : y ≤ p) :
    Vertex.Room (rate A p y) (rate A p y) := by
  have h₀ : 0 ≺ rate A p y := by
    intro z
    change 0 < split _ _ _ _
    unfold split
    split <;> assumption
  refine ⟨h₀,?_,fun z => by linarith [show 0 < rate A p y z from h₀ z],le_rfl⟩
  intro z
  change split _ _ _ _ < 1
  unfold split
  split
  · exact hp'
  exact hpy.trans_lt hp'

theorem remaining (A : Finset V) (hq : 0 < q) (hh : Erasure.scale r*q ≤ p) (hp : p < 1)
    (hη : 0 < η) (hu : η ≤ 1/2) (hl : η^4*p ≤ y) (hy : 0 < y) (hpy : y ≤ p) :
    Vertex.Left (rate A p y) (rate A p y) (rate A q (η^5*q)) η
      (fee A q y η) (Nat.clog 2 r) := by
  have hb := shared_pin hq hh hη hl
  constructor
  · intro z
    unfold rate split
    split
    · exact Erasure.span_start hq hh
    exact hb.1.span ⟨hy,hpy.trans_lt hp,by linarith,le_rfl⟩ (by linarith)
  intro z
  by_cases h : z.1 ∈ A
  · have he : fee A q y η {z} = η*y := by
      simp [fee,tariff,rate,split,share,shared,h]
      field_simp
    rw [he]
    simpa only [rate,split,if_pos h,Vertex.expose] using private_pin hq hh hη hu hy hpy
  have he : fee A q y η {z} = y := by
    simp [fee,tariff,rate,split,share,shared,h]
    field_simp
  rw [he]
  simpa only [rate,split,if_neg h,Vertex.expose] using hb.2

end
end Flagship.Containers.Routing.Fibers
