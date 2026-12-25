import JumpExtend

/-!
# Price remaining after a prefix of the leaves
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Onset
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable {L R S₀ : Finset I} {i₀ j₀ : I} {u : I → ℝ} {f g : Finset I → ℝ}
/-- T is the guaranteed price, v the excess at the center, U the total
excess in the leaves, and A an upper bound on each saving. -/
structure LocalData (w : V → ℝ) (B : Finset V) (C : I → Finset V) (L : Finset I)
    (m : ℕ) (T v U A ε : ℝ) : Prop where
  pos : ∀ z, 0 < w z
  light : Light w L (outer B C) ε
  count : L.card = m+1
  base : mass w B = T+v
  ok : ∀ i ∈ L, T ≤ mass w (C i)
  total : U = ∑ i ∈ L, (mass w (C i)-T)
  cap : ∀ i ∈ L, cut w B C i ≤ A
  low : 0 ≤ v
  high : v ≤ 1
  unit : (m:ℝ)*(T-1) ≤ 1-v

variable {C : I → Finset V} {v U A : ℝ}

omit [DecidableEq I] in
theorem LocalData.nonneg (h : LocalData w B C L m T v U A ε) : 0 ≤ U :=
  h.total.symm ▸ sum_nonneg (s:=L) fun i hi => sub_nonneg.mpr (h.ok i hi)

omit [DecidableEq I] in
theorem LocalData.remaining (h : LocalData w B C L m T v U A ε)
    (hR : R ⊆ L) :
    T + v - (R.card * (T-1+A) + U) ≤ mass w (remain B C R) := by
  have hh (i) (hi : i ∈ R) :
      mass w (C i ∩ B) ≤ (T-1+A)+(mass w (C i)-T) := by
    have hx : 1-mass w (C i \ B) ≤ cut w B C i := le_max_right _ _
    linarith only [hx,h.cap i (hR hi),mass_split (C i) B w]
  have h₁ := (shared_bound h.pos R C B).trans (sum_le_sum hh)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h₁
  have h₂ : (∑ i ∈ R, (mass w (C i)-T)) ≤ U := by
    rw [h.total]
    exact sum_le_sum_of_subset_of_nonneg hR fun i hi _ => sub_nonneg.mpr (h.ok i hi)
  unfold remain
  linarith only [h₁,h₂,h.base,mass_split B (R.biUnion C) w]

theorem LocalData.next (h : LocalData w B C L m T v U A ε)
    (hR : R ⊆ L) (hi : i₀ ∈ L \ R) :
    ((m:ℝ)-R.card)*(1-v)+2*m*v-m*U-m*(R.card+1)*A ≤
      (m:ℝ)*mass w (remain B C (insert i₀ R)) := by
  have hh := h.remaining (insert_subset (mem_sdiff.mp hi).1 hR)
  rw [card_insert_of_notMem (mem_sdiff.mp hi).2,Nat.cast_succ] at hh
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) m),
    mul_le_mul_of_nonneg_left h.unit (Nat.cast_nonneg (α:=ℝ) R.card)]

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
