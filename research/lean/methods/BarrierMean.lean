import BarrierFaces

/-!
# The average of an antitone weight decreases with the layer
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}

def sliceSum (W : Finset V) (i : ℕ) (f : Finset V → ℝ) :=
  ∑ X ∈ W.powersetCard i, f X

theorem slice_mono {f : Finset V → ℝ} (hf : Antitone f) (hij : i ≤ j) :
    sliceSum W j f * W.card.choose i ≤ sliceSum W i f * W.card.choose j := by
  have h : sliceSum W j f * j.choose i ≤ sliceSum W i f * (W.card-i).choose (j-i) := by
    calc
      _ = ∑ Y ∈ W.powersetCard j, ∑ X ∈ W.powersetCard i,
          if X ⊆ Y then f Y else 0 := by
        rw [sliceSum,sum_mul]
        apply sum_congr rfl
        intro Y hy
        obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp hy
        rw [←sum_filter,sum_const,lower_count h₁ h₂,nsmul_eq_mul,mul_comm]
      _ ≤ ∑ Y ∈ W.powersetCard j, ∑ X ∈ W.powersetCard i,
          if X ⊆ Y then f X else 0 := by
        apply sum_le_sum
        intro Y _
        apply sum_le_sum
        intro X _
        split
        · exact hf ‹X ⊆ Y›
        · exact le_rfl
      _ = _ := by
        rw [sum_comm,sliceSum,sum_mul]
        apply sum_congr rfl
        intro X hx
        obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp hx
        rw [←sum_filter,sum_const,upper_count h₁ h₂ hij,nsmul_eq_mul,mul_comm]
  have hc := Nat.choose_mul (n:=W.card) hij
  have h' : (W.card.choose j : ℝ) * j.choose i =
      W.card.choose i * ((W.card-i).choose (j-i):ℝ) := by exact_mod_cast hc
  have hp : (0:ℝ) < j.choose i := by exact_mod_cast Nat.choose_pos hij
  apply (mul_le_mul_iff_left₀ hp).mp
  calc
    _ = sliceSum W j f * j.choose i * W.card.choose i := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ W.card.choose i)
    _ = _ := by rw [mul_assoc (sliceSum W i f) (W.card.choose j:ℝ),h'];ring

end
end Flagship.Containers.Routing.RatioBound.Barrier
