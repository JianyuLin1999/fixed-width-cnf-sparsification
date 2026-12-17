import BarrierCells

/-!
# Converting section bounds back to survival ratios
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}

def base (W : Finset V) (p t : ℝ) := Real.exp (W.card * (p/4-t))

omit [DecidableEq V] in
theorem base_pos (W : Finset V) (p t : ℝ) : 0 < base W p t := Real.exp_pos _

omit [DecidableEq V] in
theorem base_eq (W : Finset V) (p t : ℝ) :
    base W p t = (Real.exp (p/4))^W.card / (Real.exp t)^W.card := by
  rw [base,mul_sub,Real.exp_sub,Real.exp_nat_mul,Real.exp_nat_mul]

theorem raw_bound (hd : Disjoint W D) (hp : 0 < p) (hb : 0 ≤ b)
    (h : op W (odds t) (Sprinkle.Z K D t) ≤ b * op W (odds (p/4)) (Sprinkle.Z K D (p/4))) :
    ratio K (W ∪ D) t (p/4) ≤ base W p t * b := by
  by_cases hl : Legal K ∅
  · rw [ratio,div_le_iff₀ (Z_pos (by positivity) hl _),law_split hd,law_split hd,base_eq]
    exact (div_le_div_of_nonneg_right h (by positivity)).trans_eq (by field_simp)
  · rw [ratio,Z_zero hl,zero_div]
    exact mul_nonneg (base_pos _ _ _).le hb

theorem raw_sum (hd : Disjoint W D) (hp : 0 < p) (hb : 0 ≤ b)
    (h : ∀ S ⊆ W, odds t ^ S.card * Sprinkle.Z K D t S ≤
      b * (odds (p/4) ^ S.card * Sprinkle.Z K D (p/4) S)) :
    ratio K (W ∪ D) t (p/4) ≤ base W p t * b := by
  apply raw_bound hd hp hb
  rw [op,op,mul_sum]
  exact sum_le_sum fun S hS => h S (mem_powerset.mp hS)

theorem general (g : Params W D k s p t) (X : Finset V) :
    score (family W D k s) (W ∪ D) t p X ≤ base W p t * 12^k := by
  obtain ⟨K,ha,hr⟩ := attained (family W D k s) (W ∪ D) X t (p/4)
  rw [score,←hr]
  exact raw_sum g.sep g.hp (by positivity) (fun _ hS => brief g ha hS)

theorem penalized (g : Params W D k s p t) (hx : s < (X ∩ W).card) :
    score (family W D k s) (W ∪ D) t p X ≤ base W p t * (base D p t * 12^k) := by
  obtain ⟨K,ha,hr⟩ := attained (family W D k s) (W ∪ D) X t (p/4)
  rw [score,←hr]
  exact raw_sum g.sep g.hp (mul_nonneg (base_pos _ _ _).le (by positivity))
    (fun _ hS => charged g ha hS (Or.inr hx))

end
end Flagship.Containers.Routing.RatioBound.Barrier
