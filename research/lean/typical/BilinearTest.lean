import DualTest

/-!
# Correlation between a sampled polynomial and the next rooted fluctuation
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
variable {w : Point n → ℝ}


theorem test_family (H : Graph n 2) (φ w : Point n → ℝ) (A : Finset (Point n))
    (i r h : ℕ) (G : Finset (Point n)) :
    (∑ E ∈ G, tip A i (fun X v => expansion φ r X * test H {E} h (fun _ Y => w Y) X v)) =
    tip A i (fun X v => expansion φ r X * test H G h (fun _ Y => w Y) X v) := by
  have hh := test_atoms H φ (fun _ => 1) w A i r h G
  simp only [one_mul] at hh
  rw [hh]
  congr 1
  funext X v
  congr 1
  have hy : (fun E => if E ∈ G then (1:ℝ) else 0) = (fun E => flag (E ∈ G)) := by
    funext E
    by_cases he : E ∈ G <;> simp [he,flag]
  rw [hy]
  simp only [fluct,shake_flag,test]

theorem bilinear (ha : Uniform A j) (hi : i < j) (hd : 0 ≤ d)
    (hm : Mixed H A h t d) (ht : r+h ≤ t) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hp : ∀ S, S.card < r → |φ S| ≤ K) (hw : ∀ Y, |w Y| ≤ 1)
    (hq : ∀ S, |ψ S| ≤ L) :
    |tip A i (fun X v => expansion φ r X * fluct H ψ w h X v)| ≤
      L * (2*(bill j t * (K*d))) := by
  have hx := test_atoms H φ ψ w A i r h univ
  simp only [mem_univ,if_true] at hx
  rw [←hx]
  refine sum_sign (fun G => ?_) hL hq
  rw [test_family]
  exact test_weighted ha hi hd hm ht hK hp hw G

theorem charge_bound (hn : 0 < n) (hL : 0 ≤ L)
    (hq : ∀ S, |ψ S| ≤ L) (H : Graph n 2) (Y : Point n) :
    |charge H ψ Y| ≤ L*2^Y.card := by
  have hy : ((nexts H Y).card:ℝ) ≤ n := by
    exact_mod_cast (card_le_univ (nexts H Y)).trans_eq (Fintype.card_fin n)
  rw [charge,abs_div,abs_mul,Nat.abs_cast,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^Y.card)]
  rw [div_le_iff₀ (by positivity)]
  have hh := (abs_sum_le_sum_abs (fun v => ψ (insert v Y)) (nexts H Y)).trans
    (sum_le_sum fun v _ => hq (insert v Y))
  rw [sum_const,nsmul_eq_mul] at hh
  exact (mul_le_mul_of_nonneg_right (hh.trans (mul_le_mul_of_nonneg_right hy hL))
    (by positivity)).trans_eq (by ring)

end
end Typical.Survival
