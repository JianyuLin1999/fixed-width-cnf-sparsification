import WeightedTip

/-!
# Superposition of arbitrary bounded real weights on marked sets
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


def charge (H : Graph n 2) (ψ : Point n → ℝ) (Y : Point n) :=
  (∑ v ∈ nexts H Y, ψ (insert v Y))*2^Y.card/n

def shake (H : Graph n 2) (ψ : Point n → ℝ) (Y : Point n) (v : Fin n) :=
  (if v ∈ Y then 0 else ψ (insert v Y)) - charge H ψ Y

def fluct (H : Graph n 2) (ψ w : Point n → ℝ) (h : ℕ) (X : Point n) (v : Fin n) :=
  ∑ Y ∈ short h X, w Y * shake H ψ Y v

theorem eval_flag (G : Finset (Point n)) (Y : Point n) (v : Fin n) :
    flag (v ∈ row G Y) = if v ∈ Y then 0 else flag (insert v Y ∈ G) := by
  by_cases hv : v ∈ Y <;> simp [flag,mem_row,hv]

theorem charge_flag (H : Graph n 2) (G : Finset (Point n)) (Y : Point n) :
    charge H (fun E => flag (E ∈ G)) Y = freq H G Y := by
  have h : ∑ v ∈ nexts H Y, flag (insert v Y ∈ G) =
      ∑ v ∈ nexts H Y, flag (v ∈ row G Y) := by
    apply sum_congr rfl
    exact fun v hv => by rw [eval_flag,if_neg (mem_nexts.mp hv).1]
  unfold charge freq
  rw [h,flag_sum]
  congr 4
  ext v
  simp [and_comm]

theorem shake_flag (H : Graph n 2) (G : Finset (Point n)) (Y : Point n) (v : Fin n) :
    shake H (fun E => flag (E ∈ G)) Y v = mark H G Y v := by
  rw [shake,mark,eval_flag,charge_flag]

theorem sum_select (G : Finset (Point n)) (Y : Point n) (ψ : Point n → ℝ) :
    ∑ E ∈ G, ψ E * flag (Y ∈ ({E} : Finset (Point n))) = if Y ∈ G then ψ Y else 0 := by
  simp [flag]

theorem charge_linear (H : Graph n 2) (ψ : Point n → ℝ) (Y : Point n) (G : Finset (Point n)) :
    ∑ E ∈ G, ψ E * freq H {E} Y =
      charge H (fun E => if E ∈ G then ψ E else 0) Y := by
  simp only [←charge_flag,charge,←mul_div_assoc,←mul_assoc,←sum_div,←sum_mul,mul_sum]
  rw [sum_comm]
  simp only [sum_select]

theorem shake_linear (H : Graph n 2) (ψ : Point n → ℝ) (Y : Point n) (G : Finset (Point n))
    (v : Fin n) :
    ∑ E ∈ G, ψ E * mark H {E} Y v =
      shake H (fun E => if E ∈ G then ψ E else 0) Y v := by
  simp only [mark,mul_sub,sum_sub_distrib,charge_linear,shake,eval_flag]
  split
  · simp
  rw [sum_select]

end
end Typical.Survival
