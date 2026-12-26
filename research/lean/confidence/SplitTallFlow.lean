import SplitWidthFailure

/-!
# A balanced charge between two opposite large row classes
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V} {v₀ u₀ : V}
variable {w : V → ℝ} {t s x y p q z d T : ℝ}
variable {m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j : I}

def imbalance (p q : ℝ) := 2 * (q-p)/(p+q)

theorem imbalance_swap (p q : ℝ) : imbalance p q = -imbalance q p := by
  unfold imbalance
  rw [add_comm q p,←neg_div,←mul_neg,neg_sub]

theorem imbalance_bound (hp : 0 ≤ p) (hq : 0 ≤ q) :
    q - p ≤ q * imbalance p q := by
  rcases (add_nonneg hp hq).eq_or_lt with h|h
  · have hp' : p = 0 := by linarith
    have hq' : q = 0 := by linarith
    simp [hp',hq']
  unfold imbalance
  rw [←mul_div_assoc,le_div_iff₀ h]
  linarith only [sq_nonneg (p-q)]

def tallFlow (W : Finset V) (w : V → ℝ) (f : I → Finset V) (J : Finset I)
    (v u : V) : ℝ :=
  if Disjoint (omissions f J v) (omissions f J u) then
    w v * w u * imbalance (mass w (bloc W f J (omissions f J v)))
                           (mass w (bloc W f J (omissions f J u)))
  else 0

theorem tallFlow_swap (v u : V) :
    tallFlow W w f J v u = -tallFlow W w f J u v := by
  unfold tallFlow
  by_cases hd : Disjoint (omissions f J v) (omissions f J u)
  · rw [if_pos hd,if_pos hd.symm,mul_comm (w u) (w v),imbalance_swap,mul_neg]
  rw [if_neg hd,if_neg (fun h => hd h.symm),neg_zero]

theorem tallFlow_zero :
    ∑ v ∈ large W f J, ∑ u ∈ large W f J, tallFlow W w f J v u = 0 := by
  let t := ∑ v ∈ large W f J, ∑ u ∈ large W f J, tallFlow W w f J v u
  have he : t = -t := by
    unfold t
    conv_lhs => rw [sum_comm]
    rw [←sum_neg_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [←sum_neg_distrib]
    exact sum_congr rfl fun v _ => tallFlow_swap _ _
  exact show t = 0 by linarith

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
