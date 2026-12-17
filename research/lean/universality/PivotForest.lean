import PivotGrowth

/-!
# Counting restrictions, including a fixed root in an arbitrary component
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

variable {R : Finset (Fin n → Fin m)} {z₀ t₀ : Fin m}


def countCap (m Δ k v : ℕ) := m^k * (2*Δ+1)^v

theorem countCap_join (m Δ i j a b : ℕ) :
    countCap m Δ (i+j) (a+b) = countCap m Δ i a * countCap m Δ j b := by
  unfold countCap
  rw [pow_add,pow_add]
  ac_rfl

theorem Parts.count (hp : Parts C k) (z : Fin m) (hc : C ⊆ pairs n)
    (hj : J ⊆ pairs m) (hd : Deg J Δ) (hr : ∀ f ∈ R, respects C J f) :
    (traces z (vertices C) R).card ≤ countCap m Δ k (vertices C).card ∧
    ∀ v ∈ vertices C, ∀ a : Fin m, (∀ f ∈ R, f v = a) →
       m * (traces z (vertices C) R).card ≤ countCap m Δ k (vertices C).card := by
  induction hp with
  | @one C h =>
    have unit (v : Fin n) (hv : v ∈ vertices C) := (h.grow z hj hd hr
      (singleton_subset_iff.mpr hv) (singleton_nonempty _)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)))
    simp only [countCap,pow_one]
    constructor
    · obtain ⟨v,hv⟩ := card_pos.mp (lt_of_lt_of_le (by decide) (vertex_two h.1 hc))
      exact (unit v hv).trans (Nat.mul_le_mul_right _ (traces_single ..))
    intro v hv a hf
    refine Nat.mul_le_mul_left _ ((unit v hv).trans ?_)
    simpa using Nat.mul_le_mul_right ((2*Δ+1)^(vertices C).card) (traces_pinned z hf)
  | @join A B i j _ _ h ih ij =>
    obtain ⟨ha,hb⟩ := union_subset_iff.mp hc
    obtain ⟨a₁,a₂⟩ := ih ha (fun f hf => (hr f hf).mono subset_union_left)
    obtain ⟨b₁,b₂⟩ := ij hb (fun f hf => (hr f hf).mono subset_union_right)
    rw [union_vertices,card_union_of_disjoint h,countCap_join]
    have h' := trace_union z (vertices A) (vertices B) R
    refine ⟨h'.trans (Nat.mul_le_mul a₁ b₁),?_⟩
    intro v hv a hf
    refine (Nat.mul_le_mul_left m h').trans ?_
    rcases mem_union.mp hv with hv|hv
    · rw [← mul_assoc]
      exact Nat.mul_le_mul (a₂ v hv a hf) b₁
    rw [mul_left_comm]
    exact Nat.mul_le_mul a₁ (b₂ v hv a hf)

end
end Flagship.Containers.Routing.Universality.Pivot
