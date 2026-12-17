import AxisLoss

/-!
# Choosing enough directions before the prime grows
-/
namespace Flagship.Folded
open Finset Filter Function Polynomial
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w : ℕ}


variable [Fact p.Prime] {γ : ZMod p}

variable {v w z x y : Point p K} {i j : ZMod p} {D : Finset (ZMod p)}

variable {ι : Type*} {e g : ι → Point p K} {A : Finset ι} {B : Finset (Point p K)}
variable {I I' : Finset (ZMod p)}

omit [Fact p.Prime] in
theorem integer_extent {s P Q R H d j c b k : ℕ} (hg : 0 < P)
    (he : Q ≤ s + j*(c*p^k)) (hs : s*(j*H) ≤ k*P^2)
    (hj : 2*b*k*d < j) (h₁ : P ≤ d*H) (h₂ : P ≤ b*R)
    (h₃ : 2*b*j*c ≤ p) (h₄ : P = p^(k+1)) : Q < R := by
  have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at h₂;omega)
  have hj' : 0 < j := Nat.lt_of_le_of_lt (Nat.zero_le _) hj
  have ht : 2*b*s < P := by
    apply Nat.lt_of_mul_lt_mul_right (a := j*P)
    calc
      _ = 2*b*s*j*P := by ring
      _ ≤ 2*b*s*j*(d*H) := Nat.mul_le_mul_left _ h₁
      _ = 2*b*d*(s*(j*H)) := by ring
      _ ≤ 2*b*d*(k*P^2) := Nat.mul_le_mul_left _ hs
      _ = 2*b*k*d*P^2 := by ring
      _ < j*P^2 := Nat.mul_lt_mul_of_pos_right hj (by positivity)
      _ = _ := by ring
  have hu : 2*b*(j*(c*p^k)) ≤ P := by
    rw [h₄,pow_succ']
    exact le_trans (le_of_eq (by show _ = (2*b*j*c)*p^k; ring)) (Nat.mul_le_mul_right _ h₃)
  apply Nat.lt_of_mul_lt_mul_left (a := 2*b)
  linarith only [ht,h₂,hu,Nat.mul_le_mul_left (2*b) he]

def escapes (I : Finset (ZMod p)) (e g : ι → Point p K) (A : Finset ι) :=
    A.filter fun v => ∀ j ∈ I, label j (e v) ≠ label j (g v)

theorem split_labels (hd : Disjoint I I') (hk : 0 < K) (hg : ∀ v ∈ A, e v ≠ g v) :
    A.card ≤ (escapes I e g A).card + (escapes I' e g A).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro v hv
  by_cases h : ∀ j ∈ I, label j (e v) ≠ label j (g v)
  · exact mem_union_left _ (mem_filter.mpr ⟨hv,h⟩)
  push Not at h
  obtain ⟨j,hj,he⟩ := h
  refine mem_union_right _ (mem_filter.mpr ⟨hv,fun i hi h' => ?_⟩)
  have hu := unique_axis hk (hg v hv) he h'
  exact disjoint_left.mp hd hj (hu.symm ▸ hi)

end
end Flagship.Folded
