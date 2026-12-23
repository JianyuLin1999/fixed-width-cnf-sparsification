import WalkTail
import HalfAsymptotic

/-!
# Joint exponential moments of an arbitrary set of rows
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real

variable [Fintype V]

theorem all_rows (S : Finset V) (m : ℕ) (g : ℕ → ℝ) :
    (law (univ : Finset (V × Fin m)) (log 2)
      fun Z => ∏ i ∈ S, g (fibre Z i).card) = trial m g ^ S.card := by
  let R := S ×ˢ (univ : Finset (Fin m))
  have he (X : Finset (V × Fin m)) (_ : X ⊆ R) (Y : Finset (V × Fin m)) (hy : Y ⊆ univ \ R) :
      (∏ i ∈ S, g (fibre (X ∪ Y) i).card) = (∏ i ∈ S, g (fibre X i).card) * (1:ℝ) := by
    rw [mul_one]
    refine prod_congr rfl fun i hi => ?_
    have h : fibre (X ∪ Y) i = fibre X i := by
      ext j
      have hn : (i,j) ∉ Y := fun hm => (mem_sdiff.mp (hy hm)).2 (by simp [R,hi])
      simp [fibre,hn]
    rw [h]
  have hh := law_product (W:=R) (U:=univ \ R) (h:=fun Z => ∏ i ∈ S, g (fibre Z i).card)
    (f:=fun Z => ∏ i ∈ S, g (fibre Z i).card) (g:=fun _ => 1) sdiff_disjoint.symm he (log 2)
  rw [union_sdiff_of_subset (subset_univ R),law_const,mul_one] at hh
  exact hh.trans (independent S m g)

def coin (V : Type*) [Fintype V] (m : ℕ) (_ : Finset (V × Fin m)) : ℝ :=
  1 / 2^(univ : Finset (V × Fin m)).card

omit [DecidableEq V] in
theorem coin_law (f : Finset (V × Fin m) → ℝ) :
    (∑ Z ∈ (univ : Finset (V × Fin m)).powerset, coin V m Z * f Z) =
      law univ (log 2) f := by
  rw [half_sum]
  unfold coin
  rw [←mul_sum,one_div,inv_mul_eq_div]

theorem sample (hr : ranked H W r) (hm : 0 < m) (ha : 0 < a) (hq : 1 ≤ q) (hy : 0 ≤ y)
    (hh : (r:ℝ) * trial m (fun j => exp (a * (q-y*j))) ≤ 1/2) :
    τ q H ≤ mean m H y := by
  let O := (univ : Finset (V × Fin m)).powerset
  let f : ℕ → ℝ := fun j => exp (a * (q-y*j))
  have hb : 0 ≤ trial m f := by
    rw [trial,half_sum]
    exact div_nonneg (sum_nonneg fun _ _ => (exp_pos _).le) (by positivity)
  have hJ : Joint O (coin V m) a (trial m f) 1 (fun _ => q) (quote y) W := by
    intro S _
    rw [coin_law,one_mul]
    exact (all_rows S m f).le
  have hn : (∑ Z ∈ O, coin V m Z) = 1 := by
    simpa only [mul_one,law_const] using coin_law (V:=V) (m:=m) (fun _ => 1)
  have h : _ := expectation hr ha (fun _ => hq) hb (half_rule hb hh)
    (fun _ _ => by unfold coin; positivity) hn
    (fun ω _ i => show 0 ≤ y * (fibre ω i).card by positivity) hJ
  unfold mean
  simp_rw [compression hr hm hy]
  rw [←coin_law]
  exact h

end
end Flagship.Containers.Routing.Half.Walk
