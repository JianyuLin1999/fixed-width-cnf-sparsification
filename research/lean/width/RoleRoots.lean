import Mathlib

/-!
# A line annihilation estimate over disjoint role grids

The root in each role is sampled independently via an arbitrary injection.
The two-root argument works over extension fields without choosing a trace
or identifying the additive character group with the coefficient space.
-/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace Flagship.Roots

variable {K B : Type*} [Field K] [Fintype B]

def roots {n : ℕ} (e : Fin n → B ↪ K) (x : Fin n → B) : K[X] :=
  ∏ i, (X - C (e i (x i)))

/-- Two successful roots force the constant and linear parts into L. -/
lemma two_roots (L : Submodule K K[X]) (q : K[X]) (a b : K) (hne : a ≠ b)
    (ha : q * (X - C a) ∈ L) (hb : q * (X - C b) ∈ L) :
    q ∈ L ∧ q * X ∈ L := by
  have h : q ∈ L := by
    have eq : (b-a) • q = q * (X - C a) - q * (X - C b) := by
      rw [Polynomial.smul_eq_C_mul, map_sub]
      ring
    have hh := L.smul_mem (b-a)⁻¹ (show (b-a) • q ∈ L by rw [eq]; exact L.sub_mem ha hb)
    rwa [inv_smul_smul₀ (sub_ne_zero.mpr hne.symm)] at hh
  refine ⟨h,?_⟩
  have eq : q * X = q * (X - C a) + a • q := by
    rw [Polynomial.smul_eq_C_mul]
    ring
  rw [eq]
  exact L.add_mem ha (L.smul_mem _ h)

/-- A fixed unannihilated monomial determines the branch to retain. -/
theorem root_count (L : Submodule K K[X]) (n : ℕ) (e : Fin n → B ↪ K)
    (q : K[X]) (j : ℕ) (hj : j ≤ n) (hn : q * X^j ∉ L) :
    Fintype.card B * (∑ x : Fin n → B, if q * roots e x ∈ L then 1 else 0) ≤
      n * Fintype.card B ^ n := by
  induction n generalizing q j with
  | zero =>
    have : j = 0 := by omega
    simp [this] at hn
    simp [roots, hn]
  | succ n ih =>
    let tail := fun i : Fin n => e i.succ
    obtain ⟨r,t,ht,hr,hsel⟩ : ∃ (r : K[X]) (t : ℕ), t ≤ n ∧ r * X^t ∉ L ∧
        (r = q ∨ r = q * X) := by
      cases j with
      | zero => exact ⟨q,0,by omega, hn, Or.inl rfl⟩
      | succ j =>
        rw [pow_succ', ← mul_assoc] at hn
        exact ⟨q*X,j,by omega,hn,Or.inr rfl⟩
    have recBound := ih tail r t ht hr
    let cons := Fin.consEquiv (n:=n) (fun _ => B)
    have form (b : B) (x : Fin n → B) :
        q * roots e (cons (b,x)) = q * roots tail x * (X - C (e 0 b)) := by
      unfold roots
      rw [Fin.prod_univ_succ]
      simp [cons, Fin.consEquiv, tail]
      ring
    have row (x : Fin n → B) :
        (∑ b : B, if q * roots e (cons (b,x)) ∈ L then 1 else 0) ≤
          1 + Fintype.card B * (if r * roots tail x ∈ L then 1 else 0) := by
      rw [sum_boole]
      split_ifs with h
      · simpa using (card_le_univ _).trans (Nat.le_add_left _ 1)
      · simp only [mul_zero, add_zero]
        apply card_le_one.mpr
        intro a ha b hb
        by_contra hne
        have aa := (mem_filter.mp ha).2
        have bb := (mem_filter.mp hb).2
        rw [form] at aa bb
        obtain ⟨h₀,h₁⟩ := two_roots _ _ _ _ ((e 0).injective.ne hne) aa bb
        apply h
        rcases hsel with rfl | rfl
        · exact h₀
        · rwa [mul_right_comm] at h₁
    rw [← cons.sum_comp (fun x => if q * roots e x ∈ L then (1:ℕ) else 0),
      Fintype.sum_prod_type, sum_comm]
    refine (Nat.mul_le_mul_left _ (sum_le_sum fun x _ => row x)).trans ?_
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
      smul_eq_mul, mul_one, ← mul_sum, pow_succ]
    calc
      _ ≤ Fintype.card B * (Fintype.card B ^ n + n * Fintype.card B ^ n) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left recBound _)
      _ = _ := by ring

abbrev Vec (K : Type*) (k : ℕ) := Fin k → K

def vec (k : ℕ) (p : K[X]) : Vec K k := fun i => p.coeff i

/-- Largest K-linear subspace in the inverse image of the character kernel. -/
def kernel {k : ℕ} (χ : AddChar (Vec K k) ℂ) : Submodule K K[X] where
  carrier := {p | ∀ a : K, χ (vec k (C a * p)) = 1}
  zero_mem' := by
    intro a
    simp [show vec k (0:K[X]) = 0 by ext; simp [vec]]
  add_mem' := by
    intro x y hx hy a
    have add : vec k (C a * (x+y)) = vec k (C a * x) + vec k (C a * y) := by
      ext i
      simp [vec,mul_add]
    rw [add, AddChar.map_add_eq_mul, hx a, hy a, one_mul]
  smul_mem' := by
    intro b x hx a
    rw [Polynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul]
    exact hx (a*b)

theorem detects {n : ℕ} (χ : AddChar (Vec K (n+1)) ℂ) (hne : χ ≠ 0) :
    ∃ j ≤ n, (X:K[X])^j ∉ kernel χ := by
  by_contra! h
  apply hne
  ext x
  have eq (i : Fin (n+1)) : χ (Pi.single i (x i)) = 1 := by
    have ha : vec (n+1) (C (x i) * X^(i:ℕ)) = Pi.single i (x i) := by
      ext j
      simp [vec, coeff_C_mul, coeff_X_pow, Pi.single_apply, Fin.val_inj, mul_ite]
    rw [← ha]
    exact h i (by omega) (x i)
  have sums (s : Finset (Fin (n+1))) : χ (∑ i ∈ s, Pi.single i (x i)) = 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [sum_insert hi, AddChar.map_add_eq_mul, eq, ih, one_mul]
  have hv : ∑ i, Pi.single i (x i) = x := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  exact hv ▸ sums univ

def direction {n : ℕ} (e : Fin n → B ↪ K) (x : Fin n → B) (u : K) : Vec K (n+1) :=
  vec (n+1) (C u * roots e x)

theorem annihilation {n : ℕ} [Nonempty B] (e : Fin n → B ↪ K)
    (χ : AddChar (Vec K (n+1)) ℂ) (hne : χ ≠ 0) :
    ((univ.filter fun x => ∀ u, χ (direction e x u) = 1).card:ℝ) ≤
      (n:ℝ) * Fintype.card (Fin n → B) / Fintype.card B := by
  obtain ⟨j,hj,hx⟩ := detects χ hne
  have h := root_count (kernel χ) n e 1 j hj (by simpa)
  rw [sum_boole] at h
  simp only [one_mul] at h
  rw [le_div_iff₀ (by positivity), mul_comm, Fintype.card_fun, Fintype.card_fin]
  change (Fintype.card B:ℝ) *
    ((univ.filter fun x => roots e x ∈ kernel χ).card:ℝ) ≤ _
  exact_mod_cast h

end Flagship.Roots
