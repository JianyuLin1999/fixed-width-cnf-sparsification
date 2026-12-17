import LiftPacking

/-!
# A sublinear deletion size and the reserve edge probability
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


def chunk (n : ℕ) (x : ℝ) := (n:ℝ) * rate n x

theorem chunk_eq (hn : 0 < n) (x : ℝ) : chunk n x = (n:ℝ)^(1-x) := by
  unfold chunk rate
  rw [sub_eq_add_neg,Real.rpow_add (by positivity),Real.rpow_one]

theorem chunk_grows (hx : x < 1) : Tendsto (fun n => chunk n x) atTop atTop := by
  refine (factor_grows (sub_pos.mpr hx)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (chunk_eq hn _).symm

def oneSize (n d : ℕ) (x : ℝ) := n%d + ⌈chunk n x⌉₊ * d

theorem chunk_bounds (hd : 0 < d) (hx : x < 1) :
    ∀ᶠ n : ℕ in atTop, chunk n x ≤ oneSize n d x ∧
      (oneSize n d x:ℝ) ≤ (3*d) * chunk n x := by
  filter_upwards [(chunk_grows hx).eventually_ge_atTop 1] with n hn
  unfold oneSize
  constructor
  · exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (Nat.le_mul_of_pos_right _ hd)
      (Nat.le_add_left ..)))
  have h : ((n%d:ℕ):ℝ) ≤ d := by exact_mod_cast (Nat.mod_lt n hd).le
  push_cast
  have h₁ := Nat.ceil_lt_add_one (show 0 ≤ chunk n x by linarith)
  nlinarith

theorem chunk_small (hx : 0 < x) (hd : 0 < d) (hx' : x < 1) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, (oneSize n d x:ℝ) ≤ a * n := by
  have ht := (rate_vanish hx).const_mul (3*d:ℝ)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_le_const ha,chunk_bounds hd hx'] with n hn hh
  refine hh.2.trans ?_
  rw [chunk,mul_left_comm,mul_comm a]
  exact mul_le_mul_of_nonneg_left hn (by positivity)

theorem chunk_residue (hx : 0 < x) (hd : 0 < d) (hx' : x < 1) :
    ∀ᶠ n : ℕ in atTop, 2*(oneSize n d x*d) ≤ n ∧ ∃ t : ℕ, oneSize n d x+t*d = n := by
  have hy : 0 < 1/(2*d:ℝ) := by positivity
  filter_upwards [chunk_small hx hd hx' hy] with n hn
  rw [one_div,le_inv_mul_iff₀ (by positivity)] at hn
  have h : 2*(oneSize n d x*d) ≤ n := by
    exact_mod_cast (show 2*((oneSize n d x:ℝ)*d) ≤ n by linarith)
  have h' := Nat.le_mul_of_pos_right (oneSize n d x) hd
  refine ⟨h,n/d - ⌈chunk n x⌉₊,?_⟩
  unfold oneSize at *
  rw [Nat.sub_mul]
  have := Nat.mod_add_div' n d
  omega

def sprinkleRate (n d : ℕ) (x : ℝ) :=
  rate n (exponent d + x/(2*(d.choose 2:ℝ)))

theorem sprinkle_pow (hΔ : 2 ≤ Δ) (hn : 0 < n) (x : ℝ) :
    sprinkleRate n (Δ+1) x ^ ((Δ+1).choose 2) =
      ((n:ℝ)^Δ)⁻¹ * rate n (x/2) := by
  have hb : 0 < (Δ+1).choose 2 := Nat.choose_pos (by omega)
  rw [sprinkleRate,rate_add hn,mul_pow,rate_pow hn]
  congr 1
  unfold rate
  rw [←Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ n)]
  congr 1
  field_simp


end
end Flagship.Containers.Routing.Universality.Pivot
