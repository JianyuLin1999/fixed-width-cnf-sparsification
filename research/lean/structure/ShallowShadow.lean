import ShallowDraw

/-!
# The graph of pairs in traces of size at most k plus one
-/
namespace Flagship.Containers.Routing.Traces
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G : Graph V} {W X C U E F S T Z : Finset V} {v : V}
variable {q p x y t a b c w D δ : ℝ} {m d k n i j : ℕ}


open Sprinkle

theorem all_pairs (hg : LinearPairs H d) (he : E ∈ H) (hs : C ⊆ E)
    (hk : 0 < k) :
    (pairs H C k).card ≤ 4*d*k*C.card := by
  let p : ℝ := 1/(2*k)
  have hp : 0 < p := by unfold p; positivity
  have h₁ : p ≤ 1 := by
    unfold p
    rw [div_le_iff₀ (by positivity)]
    linarith [show (1:ℝ) ≤ k by exact_mod_cast hk]
  have h₂ : 2*(k:ℝ)*p = 1 := by unfold p; field_simp
  let F := pairs H C k
  have hu (X : Finset V) (hx : X ⊆ C) :
      (∑ A ∈ F, mark (A ∈ layer H X 2)) ≤ d*(X.card : ℝ) := by
    have hh := sum_boole (R:=ℝ) (fun A => A ∈ layer H X 2) F
    have hf : F.filter (fun A => A ∈ layer H X 2) ⊆ layer H X 2 :=
      fun _ h => (mem_filter.mp h).2
    have hd : ((F.filter (fun A => A ∈ layer H X 2)).card : ℝ) ≤ d*(X.card : ℝ) := by
      exact_mod_cast (card_le_card hf).trans (hg E he X (hx.trans hs))
    refine le_trans (le_of_eq ?_) (hh.le.trans hd)
    refine sum_congr rfl fun A _ => ?_
    by_cases h : A ∈ layer H X 2 <;> simp [h]
  have hc := coin_mono hp.le h₁ hu
  rw [coin_sum F C p (fun A X => mark (A ∈ layer H X 2))] at hc
  have hd : coin C p (fun X => d*(X.card : ℝ)) = d*(C.card*p) := by
    rw [←mean_size C p]
    unfold coin
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [hd] at hc
  have hl := (sum_le_sum (s:=F) (fun _ h => half_square hp h₁ h₂ h)).trans hc
  rw [sum_const,nsmul_eq_mul] at hl
  suffices h : (F.card : ℝ) ≤ 4*d*k*C.card by exact_mod_cast h
  apply le_of_mul_le_mul_right _ (show 0 < p^2/2 by positivity)
  refine hl.trans_eq ?_
  linear_combination -(d:ℝ)*C.card*p*h₂

end
end Flagship.Containers.Routing.Traces
