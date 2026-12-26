import FlexPrices

/-!
# A bound against every induced subproblem
-/
namespace Flagship.Containers.Routing.WeightedCells
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {ι : Type v}
variable {H : Graph V} {S C T W I J U A B F X : Finset V} {v : V}
variable {w d β a b : V → ℝ} {t x y z : ℝ} {r : ℕ}

def fee (w β : V → ℝ) (t : ℝ) (T : Finset V) :=
  ∑ i ∈ T, (β i*(t*w i) - log (1-β i))

def excess (w β : V → ℝ) (t : ℝ) (H : Graph V) (A : Finset V) :=
  max 0 (Profile.Dloss H A w t - t*load w β A)

omit [DecidableEq V] in
theorem fee_eq (w β : V → ℝ) (t : ℝ) (T : Finset V) :
    fee w β t T + base w β t T = pay w β t T := by
  unfold fee base pay
  rw [←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem base_split (hc : T ⊆ C) (w β : V → ℝ) (t : ℝ) :
    base w β t (C \ T) + base w β t T = base w β t C :=
  sum_sdiff hc

theorem excess_eq (hw : ∀ i, 0 ≤ w i) (ht : 0 < t) (hs : Legal H ∅)
    (A : Finset V) (β : V → ℝ) :
    Profile.Dloss H A w t - t*load w β A =
      base w β t A - log (part w t H ∅ A) := by
  have he : Profile.survive H A w t =
      exp (-(t*∑ i ∈ A, w i)) * part w t H ∅ A := by
    simp only [Profile.survive,Profile.mean,part,empty_union]
  rw [Profile.Dloss,he,log_mul (exp_pos _).ne' (part_pos hw ht hs A).ne',log_exp]
  linarith only [base_add w β t A]

theorem priced (hw : ∀ i, 0 ≤ w i) (ht : 0 < t) (hs : Legal H ∅)
    (h₁ : T ⊆ C) (h₂ : C ⊆ W)
    (hp : ∀ B ⊆ W, pay w β t T + base w β t (C \ T) ≤ localBound w β t H ∅ W B)
    (hA : A ⊆ W) :
    fee w β t T + excess w β t H A ≤ base w β t (W \ C) := by
  have ha := hp A hA
  have he := hp ∅ (empty_subset _)
  have h₀ : part w t H ∅ ∅ = 1 := by simp [part,Profile.line,okay,hs]
  have hz : pay w β t ∅ = 0 := by simp [pay]
  have hu : base w β t ∅ = 0 := by simp [base]
  rw [localBound,hz] at ha
  rw [localBound,h₀,hz,hu,log_one] at he
  rw [excess,excess_eq hw ht hs,add_max]
  have hf := fee_eq w β t T
  have hg := base_split h₁ w β t
  have hh := base_split h₂ w β t
  exact max_le (by linarith only [he,hf,hg,hh]) (by linarith only [ha,hf,hg,hh])

end
end Flagship.Containers.Routing.WeightedCells
