import BlockSides

/-!
# A bound for any selected pairs across two queries
-/
namespace Flagship.Containers.Routing.Transversal
open Finset Function Fragments
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b f g : Finset V → ℝ}

namespace Stability

namespace Family
variable (T : Family V k)

def cross (X : Finset V) (D : V → Finset V) := ∑ v ∈ X, ∑ u ∈ D v, T.joint v u

theorem segment (hk : 0 < k) (hv : v ∈ T.free)
    (hf : T.required F) (hF : F.card ≤ k) (hn : v ∉ F) (hy : Y ⊆ F) :
    (penalty k * k) * (∑ u ∈ Y, T.joint v u) ≤
      Y.card * (penalty k * T.load v + 2 * scalar k * T.spent v) := by
  have h := mul_le_mul_of_nonneg_left
    ((T.yes hv).portion hk (T.further hf hv hn) hF hy) (nn k)
  have he : (∑ u ∈ Y, T.joint v u) = scalar k * (T.yes hv).loads Y := by
    rw [loads,mul_sum]
    exact sum_congr rfl fun u hu => (T.cost_two hv
      (show u ≠ v from by rintro rfl; exact hn (hy hu))).symm
  rw [he,T.spent_yes hv,←T.cost_yes hv]
  linarith only [h]

theorem partners (hk : 0 < k) (he : T.required E) (hE : E.card ≤ k) (hv : v ∈ E)
    (hf : T.required F) (hF : F.card ≤ k) (hn : v ∉ F) (hy : Y ⊆ F) :
    (penalty k * (k:ℝ)^2) * (∑ u ∈ Y, T.joint v u) ≤
      Y.card * (penalty k * T.total + 2 * T.gap) + (2*(k*scalar k)-1) * k * T.spent v := by
  have hs := T.segment hk (he.1 hv) hf hF hn hy
  have h₁ : (Y.card:ℝ) ≤ k := by exact_mod_cast (card_le_card hy).trans hF
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) k),
    mul_le_mul_of_nonneg_left (T.account hk he hE hv) (Nat.cast_nonneg (α:=ℝ) Y.card),
    mul_le_mul_of_nonneg_right h₁ (mul_nonneg (beta_half hk) (T.nonneg (he.1 hv)))]

theorem paired (hk : 0 < k) (he : T.required E) (hE : E.card ≤ k) (hx : X ⊆ E)
    {D : V → Finset V}
    (hy : ∀ v ∈ X, ∃ F, T.required F ∧ F.card ≤ k ∧ v ∉ F ∧ D v ⊆ F) :
    (penalty k * (k:ℝ)^2) * T.cross X D ≤ (∑ v ∈ X, ((D v).card:ℝ)) * (penalty k * T.total + 2 * T.gap) +
      2 * (2*(k*scalar k)-1) * (k:ℝ)^2 * T.gap := by
  have h (v : V) (hv : v ∈ X) :
      (penalty k * (k:ℝ)^2) * (∑ u ∈ D v, T.joint v u) ≤
        (D v).card * (penalty k * T.total + 2 * T.gap) + (2*(k*scalar k)-1) * k * T.spent v := by
    obtain ⟨_,hf,hF,hn,hs⟩ := hy v hv
    exact T.partners hk he hE (hx hv) hf hF hn hs
  have hsub : (∑ v ∈ X, T.spent v) ≤ ∑ v ∈ E, T.spent v :=
    sum_le_sum_of_subset_of_nonneg hx fun v hv _ => T.nonneg (he.1 hv)
  have ht := sum_le_sum h
  rw [←mul_sum,sum_add_distrib,←sum_mul,←mul_sum] at ht
  refine ht.trans (add_le_add le_rfl ?_)
  linarith only [mul_le_mul_of_nonneg_left (hsub.trans (T.budget hk he hE))
    (mul_nonneg (beta_half hk) (Nat.cast_nonneg k))]

end Family

end Stability

end
end Flagship.Containers.Routing.Transversal
