import PruningLaw

/-!
# Exponential loss for failing to obtain a clean set of slots
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

variable {S : Finset (Finset V)} {T : X → Finset V}
    {A : X → Finset I} {f : X → I → Finset V} {μ : X → ℝ} {Ω : Finset X} {q : ℝ}

theorem subsum (S : Finset (Finset V)) (hq : 0 ≤ q) (d : ℕ) :
    ∑ B ∈ S.powerset, (q^d)^B.card ≤ Real.exp (S.card*q^d) := by
  have he := prod_one_add (f:=fun _ : Finset V => q^d) S
  simp only [prod_const] at he
  rw [← he,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp (q^d)]) _

theorem Certificate.failure (h : Certificate Ω μ T A f q d r S) (hd : 0 < d) :
    mass μ (Ω.filter fun x => ¬ Works S (T x) (A x) (f x) d r) ≤
      Real.exp (-(r:ℝ)/2)*mass μ Ω := by
  let B := S.powerset.filter fun U => d*U.card ≤ (area U).card
  let E := fun U => Ω.filter fun x => escape S (T x) (A x) (f x) d r (area U)
  have hs : (Ω.filter fun x => ¬ Works S (T x) (A x) (f x) d r) ⊆ B.biUnion E := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨U,hu,hl,hh⟩ := escape_if_failure hd (h.distinct x hx) he
    exact mem_biUnion.mpr ⟨U,mem_filter.mpr ⟨hu,hl⟩,mem_filter.mpr ⟨hx,hh⟩⟩
  have hm := mass_nn h.nn Ω
  have hq := h.qnn
  have he (U) (hu : U ∈ B) :
      mass μ (E U) ≤ Real.exp (-(r:ℝ))*(q^d)^U.card*mass μ Ω := by
    apply (h.escape_mass (area U)).trans
    rw [← pow_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hq h.qone (mem_filter.mp hu).2) (Real.exp_pos _).le) hm
  refine (mass_mono h.nn hs).trans ((mass_biUnion h.nn B E).trans ((sum_le_sum he).trans ?_))
  rw [← sum_mul,← mul_sum]
  apply mul_le_mul_of_nonneg_right _ hm
  have hb : B ⊆ S.powerset := filter_subset _ _
  have hc : ∑ U ∈ B, (q^d)^U.card ≤ Real.exp ((r:ℝ)/2) :=
    (sum_le_sum_of_subset_of_nonneg hb (fun _ _ _ => by positivity)).trans
      ((subsum S hq d).trans (Real.exp_le_exp.mpr h.price))
  refine (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith

end
end Robust.Explicit
