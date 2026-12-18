import TilingGray
import ParitySharp

/-!
# Partition budgets for four-leaf blocks and the first exact values
-/
namespace Flagship.Binary.Multiplicity.Boxes
open Finset Function Rate
open scoped Classical
noncomputable section
variable {b t s n m i j k : ℕ} {u v : Fin t} {a d e : Fin b}
variable {w : Pattern t b} {A : Assignment (t*b)} {o : Option (Fin b)}
variable {ι κ : Type} {g : ι → Fin t → Cell b} {h : κ → Fin n → Cell b}

def budgets (t b : ℕ) : Set ℕ := {k | ∃ m, ∃ C : Fin m → CNF (t*b),
    covered C = sol (blocks t b) ∧ (∀ i, width 2 (C i)) ∧ (∀ i, (C i).card ≤ k) ∧
    Bounded C 1}

theorem feasible (h : 1 ∈ prices t b s) : t*b-s ∈ budgets t b := by
  obtain ⟨m,C,ht,hl⟩ := h
  refine ⟨m,C,ht.exact_cover,ht.narrow,fun i => ?_,hl⟩
  have := ht.budget i
  omega

theorem necessary (h : k ∈ budgets t 4) : 3^(t*4-k+t) ≤ 5^t := by
  by_cases hk : k ≤ t*4
  · obtain ⟨m,C,hc,hw,hk',hl⟩ := h
    have hs : Scheme C (t*4-k) := by
      refine ⟨hc,hw,fun i => ?_⟩
      have := hk' i
      omega
    have h₀ := Parity.disjoint hs hl
    norm_num at h₀
    rw [pow_add]
    exact_mod_cast h₀
  rw [Nat.sub_eq_zero_of_le (by omega),zero_add]
  exact Nat.pow_le_pow_left (by decide) _

theorem bound (t : ℕ) : t*4-t/3 ∈ budgets t 4 := feasible (chunks t)

theorem least_of_power (h : k ∈ budgets t 4) (ht : k ≤ t*4) (he : 5^t < 3^(t*4-k+t+1)) :
    IsLeast (budgets t 4) k := by
  refine ⟨h,fun j hj => ?_⟩
  by_contra! hjk
  have h₀ := necessary hj
  exact (he.trans_le (Nat.pow_le_pow_right (by decide) (by omega))).not_ge h₀

theorem small :
    IsLeast (budgets 1 4) 4 ∧ IsLeast (budgets 2 4) 8 ∧
    IsLeast (budgets 3 4) 11 ∧ IsLeast (budgets 4 4) 15 ∧
    IsLeast (budgets 6 4) 22 := by
  exact ⟨least_of_power (bound 1) (by decide) (by decide),least_of_power (bound 2) (by decide) (by decide),
    least_of_power (bound 3) (by decide) (by decide),least_of_power (bound 4) (by decide) (by decide),
    least_of_power (bound 6) (by decide) (by decide)⟩

end
end Flagship.Binary.Multiplicity.Boxes
