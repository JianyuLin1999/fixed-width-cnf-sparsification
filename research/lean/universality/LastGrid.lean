import LastCurve

/-!
# Uniform comparison using finitely many distribution levels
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

namespace Hit.Last
open OrderLaw Twins
variable {R Q : Finset (Host n)} {σ : Fin m ↪ Fin n} {τ : Fin (m+1) ↪ Fin n}


theorem at_level (s : ℕ) (hy : 0 < y) (hy' : y < 1) : ∃ x, cdf s x = y := by
  obtain ⟨a,ha⟩ := ((lower_cut s).eventually_lt_const hy).exists
  obtain ⟨b,hb⟩ := (Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const (sub_pos.mpr hy')).exists
  have h₁ : Real.exp (-Real.exp (-b)) ≤ cdf s b := by
    have h := single_le_sum (s:=range (s+1)) (a:=0) (f:=poissonOne (Real.exp (-b)))
      (fun i _ => by unfold poissonOne monoTerm; positivity) (by simp)
    simpa [cdf,poissonLE,poissonOne,monoTerm] using h
  have h₂ : y ≤ cdf s b := by
    change Real.exp (-b) < 1-y at hb
    linarith [Real.add_one_le_exp (-Real.exp (-b))]
  have hc : Continuous (cdf s) := by
    unfold cdf poissonLE poissonOne monoTerm
    fun_prop
  exact intermediate_value_univ a b hc ⟨ha.le,h₂⟩

theorem grid_between (ha : 0 ≤ a) (hb : u ≤ 1) (he : 0 < ε) (hu : a + 3*ε < u) :
    ∃ j ∈ range (⌈1/ε⌉₊+1), a + ε < (j:ℝ)*ε ∧ (j:ℝ)*ε + ε < u := by
  let i := ⌊(a+ε)/ε⌋₊
  have hi : (a+ε)/ε < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have hj : (i:ℝ) ≤ (a+ε)/ε := Nat.floor_le (by positivity)
  rw [div_lt_iff₀ he] at hi
  rw [le_div_iff₀ he] at hj
  have hm : ((i+1:ℕ):ℝ)*ε+ε < u := by push_cast; linarith
  refine ⟨i+1,?_,by push_cast; exact hi,hm⟩
  rw [mem_range,Nat.lt_succ_iff,← Nat.cast_le (α:=ℝ)]
  exact le_trans ((le_div_iff₀ he).mpr (by linarith)) (Nat.le_ceil _)

def aligned (n Δ s : ℕ) (ε y : ℝ) : Prop :=
  0 < y → y < 1 → ∃ q, 0 ≤ q ∧ q ≤ 1 ∧ cdf s (scaled n Δ q) = y ∧
    |chanceLE n Δ s q - y| < ε

theorem align (hΔ : 2 ≤ Δ) (he : 0 < ε) (s : ℕ) (y : ℝ) :
    ∀ᶠ n : ℕ in atTop, aligned n Δ s ε y := by
  by_cases hy : 0 < y ∧ y < 1
  · obtain ⟨x,hx⟩ := at_level s hy.1 hy.2
    filter_upwards [scaled_window hΔ x, (Metric.tendsto_nhds.mp (cdf_lim hΔ s x)) ε he] with n hp hh
    intro _ _
    exact ⟨window n Δ x,hp.1,hp.2.1,by rwa [hp.2.2],by rwa [← hx,← Real.dist_eq]⟩
  exact Eventually.of_forall fun _ h₁ h₂ => (hy ⟨h₁,h₂⟩).elim

theorem grid_bound (he : 0 < ε) (hp : 0 ≤ p) (hu : p ≤ 1)
    (ha : ∀ j ∈ range (⌈1/ε⌉₊+1), aligned n Δ s ε (j*ε)) :
    |chanceLE n Δ s p - cdf s (scaled n Δ p)| ≤ 3*ε := by
  obtain ⟨h₁,h₂⟩ := chance_bounds hp hu n Δ s
  obtain ⟨h₃,h₄⟩ := cdf_bounds s (scaled n Δ p)
  apply abs_sub_le_iff.mpr
  constructor
  · by_contra! hh
    obtain ⟨j,hj,ha',hb'⟩ := grid_between h₃ h₂ he (by linarith)
    obtain ⟨q,hq,hq',hy,ht⟩ := ha j hj (by linarith) (by linarith)
    rcases le_total p q with h|h
    · linarith [chance_inc hp h hq' n Δ s,(abs_lt.mp ht).2]
    linarith [cdf_inc s (scaled_inc hq h n Δ)]
  · by_contra! hh
    obtain ⟨j,hj,ha',hb'⟩ := grid_between h₁ h₄ he (by linarith)
    obtain ⟨q,hq,hq',hy,ht⟩ := ha j hj (by linarith) (by linarith)
    rcases le_total p q with h|h
    · linarith [cdf_inc s (scaled_inc hp h n Δ)]
    linarith [chance_inc hq h hu n Δ s,(abs_lt.mp ht).1]


end Hit.Last

end
end Flagship.Containers.Routing.Universality.Pivot
