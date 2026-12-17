import FiniteWeights

/-!
# A finite second-moment argument with two exceptional events
-/
namespace Robust
open Finset
open scoped Classical
noncomputable section
variable {X : Type} {μ : X → ℝ} {I : Finset X} {a T : ℝ}

theorem cauchy_mass (hμ : ∀ x, 0 ≤ μ x) (f : X → ℝ) (I : Finset X) :
    (∑ x ∈ I, μ x*f x)^2 ≤ mass μ I * ∑ x ∈ I, μ x * f x^2 := by
  have h := sum_mul_sq_le_sq_mul_sq I (fun x => Real.sqrt (μ x))
    (fun x => Real.sqrt (μ x)*f x)
  have h₁ (x) : Real.sqrt (μ x)*(Real.sqrt (μ x)*f x) = μ x*f x := by
    rw [← mul_assoc,Real.mul_self_sqrt (hμ x)]
  simpa only [h₁,mul_pow,Real.sq_sqrt (hμ _),mass] using h

theorem high_mass (hμ : ∀ x, 0 ≤ μ x) (ht : 0 < T) (ha : 0 < a)
    (h₀ : mass μ I = 1) (f : X → ℝ) (h₁ : T ≤ ∑ x ∈ I, μ x*f x)
    (h₂ : ∑ x ∈ I, μ x*f x^2 ≤ a^4*T^2) :
    1/(4*a^4) ≤ mass μ (I.filter fun x => T/2 ≤ f x) := by
  let G := I.filter fun x => T/2 ≤ f x
  have hlow : T/2 ≤ ∑ x ∈ G, μ x*f x := by
    have haux : ∑ x ∈ I, μ x*f x ≤ (∑ x ∈ G, μ x*f x) + T/2 := by
      rw [← one_mul (T/2),← h₀,mass,sum_mul]
      unfold G
      rw [sum_filter,← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      split_ifs with hx
      · exact le_add_of_nonneg_right (mul_nonneg (hμ x) (by positivity))
      rw [zero_add]
      exact mul_le_mul_of_nonneg_left (lt_of_not_ge hx).le (hμ x)
    linarith only [h₁,haux]
  have hc := (pow_le_pow_left₀ (by positivity) hlow 2).trans (cauchy_mass hμ f G)
  have hh : ∑ x ∈ G, μ x*f x^2 ≤ a^4*T^2 := by
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun x _ _ => mul_nonneg (hμ x) (sq_nonneg _))).trans h₂
  apply (div_le_iff₀ (by positivity : 0 < 4*a^4)).mpr
  apply le_of_mul_le_mul_right _ (by positivity : 0 < T^2)
  change 1*T^2 ≤ mass μ G*(4*a^4)*T^2
  linarith only [hc.trans (mul_le_mul_of_nonneg_left hh (mass_nn hμ G))]

theorem large_energy (hμ : ∀ x, 0 ≤ μ x) (ht : 0 < T) (ha : 0 < a)
    (f : X → ℝ) (hf : ∀ x ∈ I, 0 ≤ f x) (hh : ∑ x ∈ I, μ x*f x ≤ 2*a^3*T^2) :
    mass μ (I.filter fun x => ¬ f x ≤ 32*a^7*T^2) ≤ 1/(16*a^4) := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 32*a^7*T^2)
  refine (markov hμ hf (filter_subset _ _) (fun _ hx =>
    (lt_of_not_ge (mem_filter.mp hx).2).le)).trans (hh.trans ?_)
  exact le_of_eq (by field_simp; ring)

theorem select_mass (hμ : ∀ x, 0 ≤ μ x) (ht : 0 < T) (ha : 0 < a)
    (h₀ : mass μ I = 1) (f g : X → ℝ) (P : X → Prop) (h₁ : T ≤ ∑ x ∈ I, μ x*f x)
    (h₂ : ∑ x ∈ I, μ x*f x^2 ≤ a^4*T^2)
    (hg : ∀ x ∈ I, 0 ≤ g x) (hh : ∑ x ∈ I, μ x*g x ≤ 2*a^3*T^2)
    (hb : mass μ (I.filter fun x => ¬ P x) ≤ 1/(16*a^4)) :
    1/(8*a^4) ≤ mass μ (I.filter fun x => T/2 ≤ f x ∧ g x ≤ 32*a^7*T^2 ∧ P x) := by
  let A := I.filter fun x => T/2 ≤ f x ∧ g x ≤ 32*a^7*T^2 ∧ P x
  let B := I.filter fun x => ¬ g x ≤ 32*a^7*T^2
  let C := I.filter fun x => ¬ P x
  have hi : (I.filter fun x => T/2 ≤ f x) ⊆ A ∪ B ∪ C := by
    intro x hx
    simp only [A,B,C,mem_union,mem_filter] at *
    tauto
  have hl := (high_mass hμ ht ha h₀ f h₁ h₂).trans ((mass_mono hμ hi).trans
    ((mass_union hμ _ _).trans (add_le_add_left (mass_union hμ _ _) _)))
  have hn : mass μ B ≤ 1/(16*a^4) := large_energy hμ ht ha g hg hh
  change mass μ C ≤ _ at hb
  change 1/(8*a^4) ≤ mass μ A
  have he : 1/(4*a^4) = 1/(8*a^4) + 2*(1/(16*a^4)) := by field_simp; ring
  linarith only [hl,hn,hb,he]

end
end Robust
