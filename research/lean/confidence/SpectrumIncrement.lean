import SpectrumFirst

/-!
# First-order product gain and double counting at shared sites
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

omit [DecidableEq I] in
theorem product_gain (L : Finset I) {v u : I → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hu : ∀ i, v i ≤ u i) (hu' : ∀ i, u i ≤ 1) :
    (∏ i ∈ L, v i) * (1 + ∑ i ∈ L, (u i - v i)) ≤ ∏ i ∈ L, u i := by
  classical
  induction L using Finset.induction_on with
  | empty => simp
  | @insert i L hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    have ha := mul_le_mul_of_nonneg_left ih ((hv i).trans (hu i))
    have hb : 0 ≤ 1 + (∑ j ∈ L, (u j-v j)) - v i := by
      have h₀ : 0 ≤ ∑ j ∈ L, (u j-v j) := sum_nonneg fun j _ => sub_nonneg.mpr (hu j)
      linarith [hu i,hu' i]
    have hc := mul_nonneg (mul_nonneg (sub_nonneg.mpr (hu i))
      (prod_nonneg (s:=L) (fun j _ => hv j))) hb
    linarith only [ha,hc]

theorem twice_mass [Fintype I] (hw : ∀ v, 0 < w v) (W : Finset V) (f : I → Finset V) :
    2 * mass w (twice W f univ) ≤ ∑ i, mass w (f i ∩ twice W f univ) := by
  let D := twice W f univ
  have h (i : I) : mass w (f i ∩ D) = ∑ v ∈ D, if v ∈ f i then w v else 0 := by
    rw [←sum_filter,show D.filter (fun v => v ∈ f i) = f i ∩ D by ext; simp [and_comm]]
    rfl
  change 2 * mass w D ≤ ∑ i, mass w (f i ∩ D)
  simp_rw [h]
  unfold mass
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun v hv => ?_
  obtain ⟨_,i,_,j,_,hij,hi,hj⟩ := mem_filter.mp hv
  let a (k : I) := if v ∈ f k then w v else 0
  have hs : (∑ i ∈ ({i,j} : Finset I), a i) ≤ ∑ i, a i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by
      unfold a; split <;> first | exact le_rfl | exact (hw v).le)
  rw [sum_pair hij] at hs
  simpa only [a,if_pos hi,if_pos hj,two_mul] using hs

end
end Flagship.Containers.Routing.Precision.Spectrum
