import KeepHomogeneous

/-!
# A single two-point replacement forces strict monotonicity in the insertion price
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

def atPrice (H : Graph V) (W : Finset V) (d x : ℝ) :=
  fanSum H W (fun _ => 1) (fun _ => x) (fun _ => d)

theorem atPrice_eq (H : Graph V) (W : Finset V) (d x : ℝ) :
    atPrice H W d x = ∑ Y ∈ W.powerset, ∑ R ∈ W.powerset,
      if Legal H Y ∧ fan H W Y R then x ^ R.card * ((pivots H Y R).card * d) else 0 := by
  simp only [atPrice,fanSum,transform,volume,product,prod_const,one_pow,one_mul,
    charge,sum_const,nsmul_eq_mul]

theorem strict (hf : fork H W) (hd : 0 < d) (hx : 0 ≤ x) (hxy : x < y) :
    atPrice H W d x < atPrice H W d y := by
  rw [atPrice_eq,atPrice_eq]
  have hm (Y R : Finset V) :
      (if Legal H Y ∧ fan H W Y R then x ^ R.card * ((pivots H Y R).card * d) else 0) ≤
      if Legal H Y ∧ fan H W Y R then y ^ R.card * ((pivots H Y R).card * d) else 0 := by
    split
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hxy.le _) (by positivity)
    exact le_rfl
  obtain ⟨Y,hs,hy,R,hu,hc,hp⟩ := hf
  refine sum_lt_sum (fun T _ => sum_le_sum fun Q _ => hm T Q) ⟨Y,mem_powerset.mpr hs,?_⟩
  refine sum_lt_sum (fun Q _ => hm Y Q) ⟨R,mem_powerset.mpr (inside hu),?_⟩
  simp only [if_pos (show Legal H Y ∧ fan H W Y R from ⟨hy,hu⟩),hc]
  have ht := card_pos.mpr hp
  exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hxy hx (by decide)) (by positivity)

theorem at_price_linear (hb : Based H W) (hl : linear H)
    (hr : ∀ E ∈ H, E.card = k + 1) (d : ℝ) :
    gap H W (fun _ => 1) (fun _ => d) (fun _ => 1) =
      atPrice H W d (Transversal.activity d k) := by
  simpa only [one_mul,atPrice] using
    linear_uniform hb hl hr (fun _ => 1) (fun _ => 1) d

end
end Flagship.Containers.Routing.Persistence
