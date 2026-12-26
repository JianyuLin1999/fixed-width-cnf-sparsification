import FlexCompose

/-!
# A common accounting rule on the vertices
-/
namespace Flagship.Containers.Routing.WeightedCells
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {ι : Type v}
variable {H : Graph V} {S C T W I J U A B F X : Finset V} {v : V}
variable {w d β a b : V → ℝ} {t x y z : ℝ} {r : ℕ}

def account (a b : V → ℝ) (S C : Finset V) := (∑ i ∈ S, a i) + ∑ i ∈ C, b i

def Compatible (w β a b : V → ℝ) (t : ℝ) :=
  ∃ s : ℝ, 0 < s ∧ ∀ i, a i ≤ s*(β i*(t*w i) - log (1-β i)) ∧
    s*((1-β i)*(t*w i)) ≤ b i

theorem decrease (hc : Compatible w β a b t)
    (hs : S ⊆ T) (ht : T ⊆ B) (hb : B ⊆ C)
    (hu : pay w β t T + base w β t (B \ T) < pay w β t S + base w β t (C \ S)) :
    account a b T B < account a b S C := by
  obtain ⟨s,hs₀,hh⟩ := hc
  have hl : fee w β t (T \ S) + fee w β t S = fee w β t T := sum_sdiff hs
  have hg : fee w β t (T \ S) < base w β t (C \ B) := by
    linarith only [hu,hl,fee_eq w β t T,fee_eq w β t S,
      base_split ht w β t,base_split (hs.trans (ht.trans hb)) w β t,base_split hb w β t]
  have hx : (∑ i ∈ T \ S, a i) ≤ s*fee w β t (T \ S) := by
    rw [fee,mul_sum]
    exact sum_le_sum fun i _ => (hh i).1
  have hy : s*base w β t (C \ B) ≤ ∑ i ∈ C \ B, b i := by
    rw [base,mul_sum]
    exact sum_le_sum fun i _ => (hh i).2
  have hz := (hx.trans_lt (mul_lt_mul_of_pos_left hg hs₀)).trans_le hy
  unfold account
  linarith only [hz,sum_sdiff (f:=a) hs,sum_sdiff (f:=b) hb]

omit [DecidableEq V] in
theorem strict_subset (ha : ∀ i, 0 ≤ a i) (hs : S ⊆ T) (hb : B ⊆ C)
    (hu : account a b T B < account a b S C) : B ⊂ C := by
  refine ⟨hb,fun h => ?_⟩
  have hh := sum_le_sum_of_subset_of_nonneg (f:=a) hs (fun i _ _ => ha i)
  rw [hb.antisymm h,account,account] at hu
  linarith

end
end Flagship.Containers.Routing.WeightedCells
