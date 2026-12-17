import PermDrop

/-!
# Converting the factorial bound to per-point charges
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {ι V : Type*} [Fintype V] [DecidableEq V] {W S T : Finset V} {f g : V → Fin m} {v : V}
variable {O : Finset (V → Fin m)} {A : ι → Finset V} {Y : ι → V → Fin m} {I J : Finset ι}

def fee (m k : ℕ) : ℝ := (8/(m:ℝ))^k

theorem fee_bound (hm : 0 < m) (hk : k ≤ m) (hx : x ≤ k/4)
    (hu : m.descFactorial k*i ≤ j) :
    (i:ℝ) ≤ (j:ℝ)*Real.exp (-2*x)*fee m k := by
  have h₁ : (m:ℝ)^k * i ≤ (3:ℝ)^k * j := by
    refine (mul_le_mul_of_nonneg_right (lower_desc hk) (Nat.cast_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hu) (by positivity)
  have h₂ : Real.exp (2*x) ≤ 2^k := by
    refine (Real.exp_le_exp.mpr (show 2*x ≤ k*(1/2:ℝ) by linarith)).trans ?_
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le
      ((Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num : (1:ℝ)/2 < 1)).trans (by norm_num)) k
  rw [fee, div_pow,neg_mul,Real.exp_neg]
  have h₃ : (m:ℝ)^k * i * Real.exp (2*x) ≤ (8:ℝ)^k * j := by
    refine (mul_le_mul h₁ h₂ (Real.exp_pos _).le (by positivity)).trans ?_
    rw [mul_right_comm, ←mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) k) (by positivity)
  field_simp
  convert h₃ using 1 <;> ring

def charge (A : ι → Finset V) (m : ℕ) (i : ι) := fee m (A i).card

def Light (A : ι → Finset V) (Y : ι → V → Fin m) (I : Finset ι) : Prop :=
  (∀ v, ∑ i ∈ I, (if v ∈ A i then charge A m i else 0) ≤ 1/8) ∧
  ∀ w, ∑ i ∈ I, (if w ∈ (A i).image (Y i) then charge A m i else 0) ≤ 1/8

omit [Fintype V] [DecidableEq V] in
theorem charge_nn (A : ι → Finset V) (m : ℕ) (i : ι) :
    0 ≤ charge A m i := by unfold charge fee;positivity

end
end Flagship.Containers.Routing.Universality.Pivot
