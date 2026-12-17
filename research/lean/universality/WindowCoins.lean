import WindowSieve

/-!
# Point probabilities from binomial moments, with no tail hypothesis
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}


open Sprinkle
variable {V : Type*} {W : Finset V}

theorem abs_coin_sub (hp : 0 ≤ p) (hp' : p ≤ 1)
    {f g h : Finset V → ℝ} (hb : ∀ S ⊆ W, |f S-g S| ≤ h S) :
    |coin W p f - coin W p g| ≤ coin W p h := by
  have hd : coin W p f - coin W p g = coin W p (fun S => f S-g S) := by
    simp only [coin,mul_sub,sum_sub_distrib]
  rw [hd,coin,coin]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun S hS => ?_)
  have hh := sub_nonneg.mpr hp'
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ p^S.card * (1-p)^(W.card-S.card))]
  exact mul_le_mul_of_nonneg_left (hb S (mem_powerset.mp hS)) (by positivity)

def binPrice (W : Finset V) (p : ℝ) (X : Finset V → ℕ) (l : ℕ) :=
  coin W p fun S => ((X S).choose l:ℝ)

def mass (W : Finset V) (p : ℝ) (X : Finset V → ℕ) (l : ℕ) :=
  coin W p fun S => mark (X S = l)

theorem binError (hp : 0 ≤ p) (hp' : p ≤ 1) (W : Finset V) (X : Finset V → ℕ) (l m : ℕ) :
    |(∑ i ∈ range m, (-1:ℝ)^i * ((l+i).choose l * binPrice W p X (l+i))) -
      mass W p X l| ≤ (l+m).choose l * binPrice W p X (l+m) := by
  have h := abs_coin_sub (W:=W) hp hp'
    (f:=fun S => ∑ i ∈ range m, (-1:ℝ)^i * binTerm l i (X S))
    (g:=fun S => mark (X S = l)) (h:=fun S => binTerm l m (X S))
    (fun S _ => pascal_at ..)
  rw [coin_sum _ _ _ (fun i S => (-1:ℝ)^i * binTerm l i (X S))] at h
  simpa only [mass,binTerm,coin_factor,binPrice] using h

def monoTerm (x : ℝ) (l : ℕ) := x^l/l.factorial

theorem monoTerm_eq (x : ℝ) (l i : ℕ) :
    (↑((l+i).choose l):ℝ) * monoTerm x (l+i) = monoTerm x l * monoTerm x i := by
  have h : (↑((l+i).choose l):ℝ) * l.factorial * i.factorial = (l+i).factorial := by
    exact_mod_cast (show (l+i).choose l * l.factorial * i.factorial = (l+i).factorial from
      by simpa only [Nat.add_sub_cancel_left] using
        Nat.choose_mul_factorial_mul_factorial (by omega : l ≤ l+i))
  unfold monoTerm
  rw [pow_add]
  have hl := Nat.factorial_pos l
  have hi := Nat.factorial_pos i
  have ht := Nat.factorial_pos (l+i)
  field_simp
  linear_combination (x^l * x^i) * h


end
end Flagship.Containers.Routing.Universality.Pivot
