import QuotaTransfer

/-!
# Binomial costs above a specified layer
-/
namespace Flagship.Containers.Routing.Profile
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {labels : Finset J} {Outer : Graph J} {cost : J → ℝ} {source : Finset V → Finset J}
variable {keys : Finset I} {pool : I → Finset V} {tags : I → Finset J}
variable {emit : I → Finset V → Finset J} {o e₀ : I} {σ : J → I} {ρ : J → Graph V}
variable {area : J → Finset V} {C : Graph J}

def layer (q : ℝ) (n j : ℕ) := (n.choose j : ℝ)*q^j
def upper (q : ℝ) (n j : ℕ) := ∑ k ∈ Ico j (n+1), layer q n k

theorem layer_nn (hq : 0 ≤ q) (n j : ℕ) : 0 ≤ layer q n j := by unfold layer;positivity

theorem all_layers (x : ℝ) (n : ℕ) :
    (∑ k ∈ range (n+1), layer x n k) = (1+x)^n := by
  rw [add_comm (1:ℝ) x,add_pow]
  exact sum_congr rfl fun k _ => by rw [layer,one_pow,mul_one,mul_comm]

theorem later (hq : 0 ≤ q) (k : ℕ) :
    layer q n (j+k) ≤ layer q n j * layer q n k := by
  have hh : n.choose (j+k) ≤ n.choose j * n.choose k := by
    calc
      _ ≤ n.choose (j+k) * (j+k).choose j :=
        Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega))
      _ = n.choose j*(n-j).choose k := by rw [Nat.choose_mul (by omega),Nat.add_sub_cancel_left]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))
  simp only [layer,pow_add]
  rw [mul_mul_mul_comm (n.choose j:ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (by positivity)

theorem above (hq : 0 ≤ q) (n j : ℕ) :
    upper q n j ≤ layer q n j * Real.exp (q*n) := by
  have hh : (∑ k ∈ range (n+1-j), layer q n k) ≤ Real.exp (q*n) := by
    calc
      _ ≤ ∑ k ∈ range (n+1), layer q n k :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => layer_nn hq _ _)
      _ ≤ _ := by
        rw [all_layers,mul_comm,Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity)
          (by linarith [Real.add_one_le_exp q]) n
  rw [upper,sum_Ico_eq_sum_range]
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (layer_nn hq n j))
  rw [mul_sum]
  exact sum_le_sum fun _ _ => later hq _

end
end Flagship.Containers.Routing.Profile
