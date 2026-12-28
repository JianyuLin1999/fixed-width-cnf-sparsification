import SeventeenTen
import SeventeenStrict

/-!
# Counting two additional charges outside a seven-element row
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S : Finset I} {i j : I} {k : ℕ}

/-- Use a set of outside labels together with two further tests.
The two extra labels may coincide or belong to the original set. -/
theorem Family.row_test_pair (a : Family W w f T) (hp : RowAt f J P)
    (hs : Q ⊆ J) (hd : Disjoint P Q) (hi : i ∈ J \ P) (hj : j ∈ J \ P)
    (hk : ∀ R, RowAt f J R → Disjoint P R →
      (Q ∩ R).card + ({i} ∩ R).card + ({j} ∩ R).card ≤ k) :
    (Q.card:ℝ) + 1 + 1 ≤ extra W w f J P * k := by
  have single (l : I) (hl : l ∈ J \ P) :
      1 ≤ ∑ v ∈ pool W f J P, w v * (({l} ∩ omissions f J v).card:ℝ) := by
    obtain ⟨hl,hn⟩ := mem_sdiff.mp hl
    simpa only [card_singleton,Nat.cast_one] using
      a.count hp (singleton_subset_iff.mpr hl) (disjoint_singleton_right.mpr hn)
  refine (add_le_add (add_le_add (a.count hp hs hd) (single i hi)) (single j hj)).trans ?_
  change _ ≤ mass w (pool W f J P) * k
  rw [mass,sum_mul,←sum_add_distrib,←sum_add_distrib]
  refine sum_le_sum fun v hv => ?_
  rw [←mul_add,←mul_add]
  obtain ⟨hr,he⟩ := hp.neighbor hv
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk _ hr he) (a.pos v)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
