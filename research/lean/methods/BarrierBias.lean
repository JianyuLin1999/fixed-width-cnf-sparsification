import BarrierMean

/-!
# Comparing two biases below a cardinality cutoff
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}

def chunk (W : Finset V) (s : ℕ) (x : ℝ) (f : Finset V → ℝ) :=
  ∑ X ∈ W.powerset with X.card ≤ s, x^X.card * f X

def trunc (W : Finset V) (s : ℕ) (x : ℝ) := chunk W s x (fun _ => 1)

omit [DecidableEq V] in
theorem slice_expand (W : Finset V) (s : ℕ) (x : ℝ) (f : Finset V → ℝ) :
    chunk W s x f = ∑ i ∈ range (s+1), x^i * sliceSum W i f := by
  rw [chunk,←sum_fiberwise_of_maps_to (g:=card)
    (t:=range (s+1)) (fun X hx => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hx).2))]
  apply sum_congr rfl
  intro i hi
  have h : ((W.powerset.filter fun X => X.card ≤ s).filter fun X => X.card=i) =
      W.powersetCard i := by
    ext X
    simp only [mem_filter,mem_powerset,mem_powersetCard]
    have := mem_range.mp hi
    constructor
    · rintro ⟨⟨h₁,_⟩,h₂⟩;exact ⟨h₁,h₂⟩
    · rintro ⟨h₁,h₂⟩;exact ⟨⟨h₁,by omega⟩,h₂⟩
  rw [h,sliceSum,mul_sum]
  apply sum_congr rfl
  intro X hx
  rw [(mem_powersetCard.mp hx).2]

omit [DecidableEq V] in
theorem binomial (W : Finset V) (s : ℕ) (x : ℝ) :
    trunc W s x = ∑ i ∈ range (s+1), x^i * W.card.choose i := by
  simp [trunc,slice_expand,sliceSum]

theorem bias_order (hy : 0 ≤ y) (hx : y ≤ x) (hij : i ≤ j) :
    x^i*y^j ≤ x^j*y^i := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [pow_add,pow_add]
  have := pow_le_pow_left₀ hy hx d
  have hx' := hy.trans hx
  nlinarith only [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ x^i*y^i)]

theorem pair_swap {f : Finset V → ℝ} (hf : Antitone f) (hy : 0 ≤ y)
    (hx : y ≤ x) (i j : ℕ) :
    x^i*sliceSum W i f * (y^j*W.card.choose j) +
      x^j*sliceSum W j f * (y^i*W.card.choose i) ≤
    y^i*sliceSum W i f * (x^j*W.card.choose j) +
      y^j*sliceSum W j f * (x^i*W.card.choose i) := by
  rcases le_total i j with h|h
  · linarith only [mul_nonneg (sub_nonneg.mpr (bias_order hy hx h))
      (sub_nonneg.mpr (slice_mono (W:=W) hf h))]
  · linarith only [mul_nonneg (sub_nonneg.mpr (bias_order hy hx h))
      (sub_nonneg.mpr (slice_mono (W:=W) hf h))]

end
end Flagship.Containers.Routing.RatioBound.Barrier
