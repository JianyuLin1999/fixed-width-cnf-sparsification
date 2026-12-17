import ExchangeTail

/-!
# Sampling by inclusion probability, including probability one
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}


/-- The Bernoulli law with actual inclusion probability p, on a finite support. -/
def coin (W : Finset V) (p : ℝ) (f : Finset V → ℝ) : ℝ :=
  ∑ X ∈ W.powerset, p^X.card * (1-p)^(W.card-X.card) * f X

theorem coin_insert (hv : v ∉ W) (p : ℝ) (f : Finset V → ℝ) :
    coin (insert v W) p f =
    (1-p) * coin W p f + p * coin W p (fun X => f (insert v X)) := by
  unfold coin
  rw [sum_powerset_insert hv,card_insert_of_notMem hv,mul_sum,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro X hx
    have hh := card_le_card (mem_powerset.mp hx)
    rw [show W.card+1-X.card = W.card-X.card+1 by omega,pow_succ]
    ring
  · apply sum_congr rfl
    intro X hx
    have hn : v ∉ X := fun h => hv (mem_powerset.mp hx h)
    rw [card_insert_of_notMem hn,pow_succ,Nat.add_sub_add_right]
    ring

theorem compare_coin (hp : 0 ≤ p) (hp' : p ≤ 1)
    (W : Finset V) {f : Finset V → ℝ} (hf : Antitone f) :
    coin W p f ≤ law W p f := by
  induction W using Finset.induction_on generalizing f with
  | empty => simp [coin,law,op]
  | @insert v W hv ih =>
    let g := fun X : Finset V => f (insert v X)
    have hg : Antitone g := fun _ _ hs => hf (insert_subset_insert v hs)
    have hh := law_mono (W:=W) (f:=g) (g:=f) hp (fun X _ => hf (subset_insert v X))
    have h₀ : chance p ≤ p := by rw [chance]; linarith [Real.add_one_le_exp (-p)]
    rw [coin_insert hv,law_insert hv]
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih hf) (sub_nonneg.mpr hp'))
      (mul_le_mul_of_nonneg_left (ih hg) hp)).trans ?_
    dsimp only [g] at *
    linarith [mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr hh)]

theorem probability_bound (hp : 0 ≤ p) (hp' : p ≤ 1) (hb : Based H W) :
    coin W p (okay H) ≤ Real.exp (-loss (odds p) H W) := by
  have hm : Antitone (okay H) := by
    intro X Y h
    by_cases hy : Legal H Y
    · simp [okay,hy,hy.mono h]
    · simp only [okay,if_neg hy]; split <;> norm_num
  obtain ⟨hz,he⟩ := log_okay (fun E he => (hb E he).1) hp W
  exact (compare_coin hp hp' W hm).trans ((Real.log_le_iff_le_exp hz).mp he.le)



end
end Flagship.Containers.Routing
