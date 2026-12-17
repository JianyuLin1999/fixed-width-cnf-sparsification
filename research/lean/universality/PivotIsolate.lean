import PivotObstacle

/-!
# The one- and two-vertex isolation bounds
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}


def exposure (n Δ : ℕ) (p : ℝ) := ((n-1).choose Δ:ℝ) * p^((Δ+1).choose 2)

def low (n Δ : ℕ) (p : ℝ) := Real.exp (-(1+2*p^((Δ+1).choose 2))*exposure n Δ p)

def dependence (n Δ : ℕ) (x p : ℝ) :=
  2 * (x+2*p^((Δ+1).choose 2)) * exposure n Δ p + (n:ℝ)^(Δ-1)*p^((Δ+1).choose 2)

theorem none_bounds (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : 0 ≤ x)
    (hb : overlapsBounded n d p x) (hs : H ⊆ layer n d) :
    (1-p^(d.choose 2))^H.card ≤ coin (pairs n) p (shield complete H) ∧
      coin (pairs n) p (shield complete H) ≤
        Real.exp (-(p^(d.choose 2)*(1-2^d*x))*H.card) := by
  apply witness_bounds hp hp' (fun T ht =>
    ⟨complete_pairs _,complete_size_of (mem_powersetCard.mp (hs ht)).2⟩)
  intro T ht S hS hn
  exact boost_le hp hx (hS.trans hs) (mem_powersetCard.mp (hs ht)).2 hn hb

theorem isolate_low (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : 0 ≤ x)
    (hb : overlapsBounded n (Δ+1) p x) (hr : p^((Δ+1).choose 2) ≤ 1/2) (v : Fin n) :
    low n Δ p ≤ coin (pairs n) p (outside Δ v) := by
  have hs : star Δ v ⊆ layer n (Δ+1) := filter_subset ..
  refine le_trans ?_ (none_bounds hp hp' hx hb hs).1
  rw [star_size,low,exposure]
  exact le_trans (le_of_eq (congrArg Real.exp (by ring))) (log_lower hr _)

theorem isolate_pair (hΔ : 2 ≤ Δ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : 0 ≤ x)
    (hb : overlapsBounded n (Δ+1) p x) (hy : (2:ℝ)^(Δ+1)*x ≤ 1) (hv : v ≠ w') :
    coin (pairs n) p (fun G => outside Δ v G * outside Δ w' G) ≤
      Real.exp (dependence n Δ (2^(Δ+1)*x) p) * low n Δ p ^ 2 := by
  simp only [outside_pair]
  have hs : star Δ v ∪ star Δ w' ⊆ layer n (Δ+1) :=
    union_subset (filter_subset ..) (filter_subset ..)
  refine (none_bounds hp hp' hx hb hs).2.trans ?_
  have h₁ : 2*((n-1).choose Δ:ℝ) ≤ (star Δ v ∪ star Δ w').card + (n:ℝ)^(Δ-1) := by
    exact_mod_cast two_stars hΔ hv
  let z := (2:ℝ)^(Δ+1)*x
  let t := p^((Δ+1).choose 2)
  have h₂ : 0 ≤ t := by unfold t;positivity
  have h₃ : 0 ≤ z := by unfold z;positivity
  have h₄ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg h₂ (sub_nonneg.mpr hy))
  rw [low,sq,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  unfold dependence exposure
  have h₅ := mul_nonneg (by positivity : 0 ≤ (n:ℝ)^(Δ-1)) (mul_nonneg h₂ h₃)
  unfold t z at *
  linarith

end
end Flagship.Containers.Routing.Universality.Pivot
