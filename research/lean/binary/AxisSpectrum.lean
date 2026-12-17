import FoldedMessage
import SpectralBridge

/-!
# The moment curve gives at most K invisible directions
-/
namespace Flagship.Folded
open Finset Filter Function Polynomial
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w : ℕ}


variable [Fact p.Prime] {γ : ZMod p}

abbrev Point (p K : ℕ) := Vec p (K+1)

def direction (K : ℕ) (j : ZMod p) : Point p K := fun i => j^i.val

/-- Coordinate description of the characters, as in the original
SpectralPolynomial calculation. The direction here is a moment vector. -/
def frequency (v : Point p K) : AddChar (Point p K) ℂ where
  toFun x := ZMod.stdAddChar (∑ i, v i * x i)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by simp [mul_add,sum_add_distrib,AddChar.map_add_eq_mul]

theorem frequency_surj : Surjective (frequency (p:=p) (K:=K)) := by
  have hin : Injective (frequency (p:=p) (K:=K)) := by
    intro x y h
    funext i
    have he := DFunLike.congr_fun h (Pi.single i 1)
    apply ZMod.injective_stdAddChar at he
    simpa [Pi.single_apply,mul_ite] using he
  exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hin,AddChar.card_eq.symm⟩).2

theorem moment_hits (J : Finset (ZMod p)) (χ : AddChar (Point p K) ℂ) (hne : χ ≠ 0) :
    (J.filter (fun j => χ (direction K j) = 1)).card ≤ K := by
  obtain ⟨x,rfl⟩ := frequency_surj χ
  by_contra! h
  apply hne
  let H := J.filter (fun j => frequency x (direction K j) = 1)
  have hz : form x = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (Subtype.val_injective (p:=(· ∈ H))) ?_ ?_
    · intro j
      have hj := (mem_filter.mp j.property).2
      change ZMod.stdAddChar (∑ i, x i * j.val ^ i.val) = 1 at hj
      rw [← (ZMod.stdAddChar (N:=p)).map_zero_eq_one,ZMod.injective_stdAddChar.eq_iff] at hj
      simpa only [form,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X] using hj
    rw [Fintype.card_coe]
    exact (form_degree x).trans_lt (by simpa [H] using h)
  have hx : x = 0 := by
    funext i
    rw [←form_coeff x i,hz,coeff_zero]
    rfl
  subst x
  ext v
  simp [frequency]

theorem missed_axes (J : Finset (ZMod p)) (D : ZMod p → Finset (Point p K))
    (hi : ∀ j ∈ J, ∀ x, x + direction K j ∈ D j ↔ x ∈ D j)
    (R : Finset (Point p K)) (hr : ∀ z ∈ R, ∀ j ∈ J, z ∉ D j) :
    R.card * (∑ j ∈ J, (D j).card) ≤ K * (p^(K+1))^2 := by
  have h := ExplicitSpectrum.missed_count J (direction K) K (by positivity)
    (fun χ hχ => Nat.cast_le.mpr (moment_hits J χ hχ)) D hi R hr
  rw [vec_card] at h
  exact_mod_cast h

end
end Flagship.Folded
