import BilinearTest

/-!
# Polynomial prediction of the next insertion
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}
open Extensions Induced Signal Moments Blocks Links Packing
variable {γ β η θ ρ p R ξ δ : ℝ}
variable {Z σ : ℝ} {l m : ℕ}
variable {e : ℝ} {φ ψ : Point n → ℝ}


def fitted (H : Graph n 2) (ψ : Point n → ℝ) (r : ℕ) (Y : Point n) :=
  ψ Y + if Y.card < r then charge H ψ Y else 0

def predict (H : Graph n 2) (ψ : Point n → ℝ) (r : ℕ) :=
  expansion (fitted H ψ r) (r+1)

theorem fitted_bound (hn : 0 < n) (hz : 1 ≤ z) (ht : (2:ℝ)^r ≤ z)
    (hp : ∀ S, |ψ S| ≤ z) (Y : Point n) :
    |fitted H ψ r Y| ≤ 2*z^2 := by
  have hz' : 0 ≤ z := by linarith
  unfold fitted
  split
  · rename_i hy
    have h := (charge_bound hn hz' hp H Y).trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ (by norm_num) hy.le).trans ht) hz')
    exact (abs_add_le _ _).trans (by nlinarith [hp Y])
  rw [add_zero]
  nlinarith [hp Y]

theorem expand_add (ψ : Point n → ℝ) (r : ℕ) {v : Fin n} (hv : v ∉ X) :
    expansion ψ (r+1) (insert v X) = expansion ψ (r+1) X +
      ∑ Y ∈ short r X, ψ (insert v Y) := by
  simp only [expansion,short,sum_filter,sum_powerset_insert hv]
  congr 1
  apply sum_congr rfl
  intro S hs
  have h : v ∉ S := fun h => hv (mem_powerset.mp hs h)
  simp only [card_insert_of_notMem h,add_lt_add_iff_right]

theorem forecast (H : Graph n 2) (ψ : Point n → ℝ) (r : ℕ) (X : Point n) :
    predict H ψ r X = expansion ψ (r+1) X + ∑ Y ∈ short r X, charge H ψ Y := by
  have he : (short (r+1) X).filter (fun Y => Y.card < r) = short r X := by
    ext Y
    simp only [mem_filter,mem_short]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by omega⟩,h.2⟩⟩
  simp only [predict,expansion,fitted,sum_add_distrib,←sum_filter,he]

theorem predict_error (H : Graph n 2) (ψ : Point n → ℝ) (r : ℕ) {v : Fin n} (hv : v ∉ X) :
    expansion ψ (r+1) (insert v X) - predict H ψ r X =
      fluct H ψ (fun _ => 1) r X v := by
  rw [expand_add _ _ hv,forecast,add_sub_add_left_eq_sub,←sum_sub_distrib]
  refine sum_congr rfl fun Y hy => ?_
  have he : v ∉ Y := fun h => hv ((mem_short.mp hy).1 h)
  rw [shake,if_neg he,one_mul]

end
end Typical.Survival
