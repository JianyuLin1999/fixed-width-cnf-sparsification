import SplitBranch
import SplitLine

/-!
# Whole partitions and crossings of an integral price
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}

theorem Family.whole (h : Family W w f T) (p : Match f J P Q)
    (he : P ∪ Q = J) (ih : Prior W w f T J t C) (ht : t < 1)
    (hu : left W w f T J ≤ m+t) : (J.card:ℝ) ≤ (2:ℝ)^m*C := by
  have ha (R : Finset I) (hr : RowAt f J R) : (R.card:ℝ) ≤ (2:ℝ)^m*C/2 := by
    simpa using h.translate ih ht hr.sub hr.ne (m:=m) (k:=1)
      (by norm_num;linarith [h.price_drop hr])
  have h₁ := card_union_of_disjoint p.apart
  rw [he] at h₁
  rw [h₁,Nat.cast_add]
  linarith [ha _ p.first,ha _ p.second]

theorem Family.across (h : Family W w f T) (p : Match f J P Q)
    (hi : i ∈ J) (hip : i ∉ P) (hiq : i ∉ Q)
    (ih : ∀ u, 0 ≤ u → u < 1 → Prior W w f T J u (line u))
    (hy : extra W w f J P ≤ extra W w f J Q)
    (hu : left W w f T J ≤ m+t) (h₀ : 0 ≤ t) (ht : t < 1)
    (hx : t+1 < extra W w f J P) :
    (J.card:ℝ) ≤ (2:ℝ)^m * line t ∧ (t ≤ 2/5 → (J.card:ℝ) ≤ (2:ℝ)^m) := by
  let x := extra W w f J P
  rcases le_total (2+t) x with he|he
  · have h₁ := h.far p hy hu h₀ ht.le he
    exact ⟨h₁.trans (le_mul_of_one_le_right (by positivity) (line_one h₀)),fun _ => h₁⟩
  have hs : 1 ≤ x := h.gain p.first
  change t+1 < x at hx
  have h₂ : 0 ≤ t+2-x := by linarith
  have h₃ : t+2-x < 1 := by linarith
  have hn := h.advance p hi hip hiq (ih _ h₂ h₃) h₃ (zero_le_one.trans (line_one h₂)) hy
    (m:=m) (k:=1) (by norm_num; dsimp [x] at *; linarith)
  rw [pow_one] at hn
  constructor
  · exact hn.trans (mul_le_mul_of_nonneg_left
      (previous_interval hs (by linarith) h₀) (by positivity))
  intro hh
  exact hn.trans (mul_le_of_le_one_right (by positivity) (below_boundary hs hh))

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
