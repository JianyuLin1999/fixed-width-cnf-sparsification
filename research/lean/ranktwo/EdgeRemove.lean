import EdgeRound
import EdgeBilinear
import EdgeScalar

/-!
# Rebuying residual pairs after independent removals from a vertex cover
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T : ℝ}

theorem bill (hr : ranked H W 2) (ho : Loopless H)
    (hw : ∀ v, 0 < w v) (hc : Costly H w T) (hs : C ⊆ W)
    {p : V → ℝ} (hp : ∀ i ∈ C, p i ∈ Set.Icc (0:ℝ) 1) :
    2*T ≤ 2*(∑ i ∈ C, w i*(1-p i)) + crossCost H (W \ C) (W \ C) w w +
      2*crossCost H C (W \ C) (fun i => w i*p i) w +
      crossCost H C C (fun i => w i*p i^2) w := by
  let q := fun i => if i ∈ C then p i else 1
  let a := fun i => w i*q i
  let b := fun i => w i*p i
  have hq : ∀ i ∈ W, q i ∈ Set.Icc (0:ℝ) 1 := by
    intro i _
    unfold q
    split
    next h => exact hp i h
    exact ⟨zero_le_one,le_rfl⟩
  have hu : ∑ i ∈ W, w i*(1-q i) = ∑ i ∈ C, w i*(1-p i) := by
    rw [←sum_sdiff hs,sum_eq_zero (s:=W \ C) (fun i hi => by simp [q,(mem_sdiff.mp hi).2]),
      zero_add]
    exact sum_congr rfl fun i hi => by simp [q,hi]
  have hf (i : V) (hi : i ∈ W \ C) : a i = w i := by simp [a,q,(mem_sdiff.mp hi).2]
  have hg (i : V) (hi : i ∈ C) : a i = b i := by simp [a,q,b,hi]
  have he := mul_le_mul_of_nonneg_left (round_cost hr.base hw hc hq) (zero_le_two (α:=ℝ))
  rw [hu,mul_add,←cross_total hr ho,cross_split hs,
    cross_eq H hf hf,cross_eq H hg hf,cross_eq H hg hg] at he
  have hd : crossCost H C C b b ≤ crossCost H C C (fun i => w i*p i^2) w :=
    diagonal hw C p
  unfold b at hd he
  linarith only [he,hd]

theorem removal (hr : ranked H W 2) (ho : Loopless H)
    (hw : ∀ v, 0 < w v) (hc : Costly H w T) (hs : C ⊆ W)
    {p : V → ℝ} (hp : ∀ i ∈ C, p i ∈ Set.Icc (0:ℝ) 1) :
    2*T + (∑ i ∈ C, w i * saving (deg H (W \ C) w i) (deg H W w i) (p i)) ≤
    2*(∑ i ∈ C, w i) + crossCost H (W \ C) (W \ C) w w := by
  apply (add_le_add_left (bill hr ho hw hc hs hp) _).trans_eq
  simp only [crossCost,Finset.mul_sum]
  rw [show ∀ a b c d e : ℝ, a+b+c+d+e=a+c+d+e+b from fun _ _ _ _ _ => by ring]
  congr 1
  simp only [←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [saving,degree_split hs H w]
  ring

end
end Flagship.Containers.Routing.Precision.Dyad.Exact
