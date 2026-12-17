import EraseChance

/-!
# Relating two candidate extensions to a square on the preceding layer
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


def twin (A : Finset (Point n)) (i : ℕ) (φ : Point n → ℝ) :=
  tip A (i+1) fun X v => φ X * avg X (fun u => φ (insert v (X.erase u)))

def follows (A : Finset (Point n)) (i : ℕ) (φ ψ : Point n → ℝ) :=
  tip A i fun X v => φ X * ψ (insert v X)

def pairing (A : Finset (Point n)) (i : ℕ) (φ ψ : Point n → ℝ) :=
  law A i fun X => φ X * ψ X

theorem back_step (ha : Uniform A j) (hi : i < j) (φ ψ : Point n → ℝ) :
    law A (i+1) (fun X => ψ X * shiftBack φ X) = follows A i φ ψ := by
  rw [follows,deleted _ ha hi]
  congr 1
  funext X
  rw [shiftBack,cut,←avg_mul]
  exact avg_congr fun v hv => by rw [insert_erase hv,mul_comm]

theorem next_test (ha : Uniform A j) (hi : i < j) (hd : 0 ≤ d)
    (hm : Mixed H A r t d) (ht : r+1+r ≤ t) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hp : ∀ S, S.card < r+1 → |φ S| ≤ K) (hq : ∀ S, |ψ S| ≤ L) :
    |follows A i (expansion φ (r+1)) (expansion ψ (r+1)) -
     pairing A i (expansion φ (r+1)) (predict H ψ r)| ≤
      L * (2*(bill j t * (K*d))) := by
  rw [follows,pairing,←tip_before ha hi,←tip_sub]
  refine le_trans (le_of_eq (congrArg abs ?_)) (bilinear ha hi hd hm ht hK hL hp
    (w:=fun _ => 1) (by simp) hq)
  exact tip_congr ha hi fun X _ v hv => by rw [←mul_sub,predict_error H _ _ hv]

theorem twin_test (ha : Uniform A j) (hi : i+1 < j) (hd : 0 ≤ d)
    (hm : Mixed H A r t d) (ht : r+1+r ≤ t) (hL : 0 ≤ L) (hq : ∀ S, |ψ S| ≤ L) :
    |twin A i (expansion ψ (r+1)) -
     follows A i (predict H ψ r) (expansion ψ (r+1))| ≤
      L * (2*(bill j t * (L*d))) := by
  rw [twin,←back_step ha (by omega : i < j),←tip_before ha hi,←tip_sub]
  refine le_trans (le_of_eq (congrArg abs ?_)) (bilinear ha hi hd hm ht hL hL
    (fun S _ => hq S) (remain_le (i+1)) hq)
  exact tip_congr ha hi fun X hx v hv => by rw [←mul_sub,erase_shift H ψ r hx hv]

end
end Typical.Survival
