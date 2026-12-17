import ExpandChoice

/-!
# Dyadic blocks with an exact integer schedule
-/
namespace Flagship.Containers.Routing.Expansion
open Finset Function Fragments Sprinkle
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R D : ℝ} {m k n r i h s l j d : ℕ} {v : V}

/-- Steps run in reverse order, from the requested rank down to one. -/
inductive Plan (M : ℝ) : ℕ → ℕ → Prop
  | first : Plan M 1 0
  | stride {k s j n : ℕ} (hs : Plan M s n) (h₁ : s < k) (h₂ : k ≤ 2*s)
      (h₃ : j*(k-s-1) ≤ k) (h₄ : M ≤ 2^j*k) : Plan M k (n+1)

theorem block (hj : 0 < j) (ht : 0 < s) (hu : s ≤ k) (hk : Plan M k n)
    (hm : M ≤ 2^j*s) : ∃ r, 2*s ≤ r ∧ Plan M r (n+j) := by
  let e := (s-1)/j+1
  have he : 1 ≤ e := Nat.le_add_left _ _
  have he' : e ≤ s := by have := Nat.div_le_self (s-1) j; unfold e;omega
  have h₁ : j*(e-1) ≤ s := by
    unfold e; rw [Nat.add_sub_cancel];exact (Nat.mul_div_le _ _).trans (Nat.sub_le ..)
  have h₂ : s ≤ j*e := by have := Nat.lt_mul_div_succ (s-1) hj;unfold e;omega
  suffices ∀ i, Plan M (k+i*e) (n+i) from ⟨_,by omega,this j⟩
  intro i
  induction i with
  | zero => simpa using hk
  | succ i ih =>
    rw [Nat.succ_mul,←Nat.add_assoc k,←Nat.add_assoc n]
    refine Plan.stride (j:=j) ih (by omega) (by omega) ?_ ?_
    · rw [Nat.add_sub_cancel_left];omega
    · exact hm.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast
        (show s ≤ k + i*e + e by omega)) (by positivity))

def steps (l : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => steps l h + max 1 (l-h)

theorem make_plan (hm : M ≤ 2^l) (h : ℕ) : ∃ r, 2^h ≤ r ∧ Plan M r (steps l h) := by
  induction h with
  | zero => exact ⟨1,by simp,Plan.first⟩
  | succ h ih =>
    obtain ⟨k,hk,hs⟩ := ih
    rw [pow_succ',steps]
    refine block (by omega) (by positivity) hk hs (hm.trans ?_)
    push_cast
    rw [←pow_add];exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem steps_le (l h : ℕ) : steps l h ≤ h + l * min h l := by
  induction h with
  | zero => simp [steps]
  | succ h ih =>
    rw [steps]
    by_cases hh : h < l
    · rw [min_eq_left hh.le] at ih
      rw [min_eq_left hh,Nat.mul_succ]
      omega
    · rw [min_eq_right (by omega : l ≤ h)] at ih
      rw [min_eq_right (by omega : l ≤ h+1)]
      omega

theorem steps_ge (l h : ℕ) : h ≤ steps l h := by
  induction h with
  | zero => simp
  | succ h ih => rw [steps];omega

end
end Flagship.Containers.Routing.Expansion
