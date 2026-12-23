import KeepStar

/-!
# Computing all exchanges with an arbitrary reward on the inserted leaves
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

theorem hub_value (u : V) (S T : Finset V) (w : V → ℝ) :
    charge w (pivots (spokes u S) {u} T) = w u := by
  have h := without_hub (u:=u) S (notMem_erase u (({u} : Finset V) ∪ T))
  simp only [charge,pivots,sum_filter,sum_singleton,if_pos h]

theorem star_weighted (hu : u ∉ S) (z w : V → ℝ) (b : Finset V → ℝ) :
    transform (spokes u S) (insert u S) z w b =
    z u * w u * ∑ R ∈ S.powerset, if 2 ≤ R.card then b R else 0 := by
  unfold transform volume
  rw [sum_eq_single_of_mem {u} (mem_powerset.mpr (singleton_subset_iff.mpr (mem_insert_self ..)))]
  · have hl := lone (spokes_rank hu).2 u
    dsimp only
    rw [support_eq,hub_blocked hu,okay,if_pos hl,one_mul]
    rw [mul_assoc]
    simp only [product,prod_singleton,hub_value]
    apply congrArg (z u * ·)
    rw [mul_sum]
    refine sum_congr rfl fun R _ => ?_
    split <;> ring
  intro Y hy hn
  have ht : ∀ R, ¬(Legal (spokes u S) Y ∧ fan (spokes u S) (insert u S) Y R) :=
    fun _ h => hn (only_hub (mem_powerset.mp hy) h.1 h.2)
  simp [ht]

theorem star_sum (hu : u ∉ S) (z : V → ℝ) (b : Finset V → ℝ) (a : ℝ) :
    transform (spokes u S) (insert u S) z (fun _ => a) b =
    z u * a * ∑ R ∈ S.powerset, if 2 ≤ R.card then b R else 0 :=
  star_weighted hu z (fun _ => a) b

omit [DecidableEq V] in
theorem large_only (x : ℝ) (S : Finset V) :
    (∑ R ∈ S.powerset, if 2 ≤ R.card then x^R.card else 0) =
    (1+x)^S.card - 1 - S.card * x := by
  have he : (1+x)^S.card = ∑ R ∈ S.powerset, x^R.card := by
    simpa only [prod_const] using prod_one_add (f:=fun _ : V => x) S
  rw [he,eq_sub_iff_add_eq,eq_sub_iff_add_eq]
  have h (j : ℕ) : (∑ R ∈ S.powerset, if R.card = j then x^R.card else 0) =
      (S.card.choose j:ℝ) * x^j := by
    rw [←sum_filter,←powersetCard_eq_filter]
    simpa only [nsmul_eq_mul] using sum_powersetCard j S (fun n => x^n)
  have h₁ := h 1
  have h₀ := h 0
  simp only [Nat.choose_one_right,Nat.choose_zero_right,pow_one,pow_zero,Nat.cast_one,one_mul] at h₁ h₀
  rw [←h₁,←h₀,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun R _ => ?_
  rcases (show R.card = 0 ∨ R.card = 1 ∨ 2 ≤ R.card by omega) with h|h|h
  · simp [h]
  · simp [h]
  simp [h,show R.card ≠ 0 by omega,show R.card ≠ 1 by omega]

end
end Flagship.Containers.Routing.Persistence
