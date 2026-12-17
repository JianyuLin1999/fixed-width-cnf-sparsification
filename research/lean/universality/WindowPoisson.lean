import WindowCoins

/-!
# A finite sieve proof of Poisson convergence
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}


open Sprinkle
variable {V : ℕ → Type*} {W : (n : ℕ) → Finset (V n)} {p' : ℕ → ℝ}
variable {X : (n : ℕ) → Finset (V n) → ℕ}

def poissonOne (x : ℝ) (l : ℕ) := monoTerm x l * Real.exp (-x)
def poissonLE (x : ℝ) (l : ℕ) := ∑ i ∈ range (l+1), poissonOne x i

theorem monoSum (x : ℝ) (l : ℕ) :
    Tendsto (fun m : ℕ => ∑ i ∈ range m, (-1:ℝ)^i * (monoTerm x l * monoTerm x i))
      atTop (𝓝 (poissonOne x l)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (-x)).tendsto_sum_nat.const_mul (monoTerm x l)
  rw [poissonOne,Real.exp_eq_exp_ℝ]
  refine h.congr (fun m => ?_)
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by rw [neg_pow]; unfold monoTerm;ring

theorem via_moments (hp : ∀ᶠ n in atTop, 0 ≤ p' n ∧ p' n ≤ 1)
    (hb : ∀ l, Tendsto (fun n => binPrice (W n) (p' n) (X n) l)
      atTop (𝓝 (monoTerm x l))) (l : ℕ) :
    Tendsto (fun n => mass (W n) (p' n) (X n) l) atTop (𝓝 (poissonOne x l)) := by
  let f := fun (i n : ℕ) => ((l+i).choose l:ℝ) * binPrice (W n) (p' n) (X n) (l+i)
  have h (i : ℕ) : Tendsto (f i) atTop (𝓝 (monoTerm x l * monoTerm x i)) := by
    rw [←monoTerm_eq]
    exact (hb (l+i)).const_mul _
  have h0 : Tendsto (fun i => monoTerm x l * monoTerm x i) atTop (𝓝 0) := by
    simpa only [mul_zero,monoTerm] using
      ((Real.summable_pow_div_factorial x).tendsto_atTop_zero.const_mul (monoTerm x l))
  rw [Metric.tendsto_nhds]
  intro ε he
  have ht : 0 < ε/4 := by positivity
  obtain ⟨m,hm,hM⟩ := ((h0.eventually_lt_const ht).and
    ((Metric.tendsto_nhds.mp (monoSum x l)) _ ht)).exists
  have ha : monoTerm x l * monoTerm x m < ε/2 := by linarith
  have hs := tendsto_finsetSum (range m) (fun i _ => (h i).const_mul ((-1:ℝ)^i))
  filter_upwards [hp,(h m).eventually_lt_const ha,Metric.tendsto_nhds.mp hs _ ht]
    with n hn h₁ h₂
  let b := ∑ i ∈ range m, (-1:ℝ)^i * f i n
  have h₃ : dist b (poissonOne x l) < ε/2 := by
    exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add h₂ hM).trans_le (by linarith))
  refine lt_of_le_of_lt (dist_triangle _ b _) ?_
  have h₄ : dist (mass (W n) (p' n) (X n) l) b < ε/2 := by
    rw [dist_comm,Real.dist_eq]
    exact lt_of_le_of_lt (binError hn.1 hn.2 _ _ _ _) h₁
  exact (add_lt_add h₄ h₃).trans_le (by linarith)

theorem via_moments_le (hp : ∀ᶠ n in atTop, 0 ≤ p' n ∧ p' n ≤ 1)
    (hb : ∀ l, Tendsto (fun n => binPrice (W n) (p' n) (X n) l)
      atTop (𝓝 (monoTerm x l))) (l : ℕ) :
    Tendsto (fun n => coin (W n) (p' n) fun S => mark (X n S ≤ l))
      atTop (𝓝 (poissonLE x l)) := by
  refine (tendsto_finsetSum (range (l+1)) fun i _ => via_moments hp hb i).congr fun n => ?_
  unfold mass
  rw [←coin_sum _ _ _ (fun i S => mark (X n S = i))]
  congr 1
  funext S
  rw [sum_mark]
  by_cases h : X n S ≤ l
  · have he : (range (l+1)).filter (fun i => X n S = i) = {X n S} := by
      ext i
      simp only [mem_filter,mem_range,mem_singleton]
      constructor
      · exact fun hi => hi.2.symm
      · rintro rfl;exact ⟨by omega,rfl⟩
    rw [he,mark,if_pos h,card_singleton,Nat.cast_one]
  · have he : (range (l+1)).filter (fun i => X n S = i) = ∅ := by
      ext i;simp;omega
    rw [he,mark,if_neg h,card_empty,Nat.cast_zero]


end
end Flagship.Containers.Routing.Universality.Pivot
