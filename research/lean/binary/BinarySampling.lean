import Flagship
import BoxProduct

/-!
# An exponential bound for frequencies in a finite product
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
open Typical.Boxes
variable {X Y I : Type} [Fintype X] [Fintype I]

def freq (f : Fin M → X) (P : X → Prop) := (univ.filter fun i => P (f i)).card

theorem freq_exp (μ : Typical.Boxes.Law X) (P : X → Prop) :
    (μ.iid (Fin M)).E (fun f => Real.exp (freq f P)) ≤
      Real.exp (M * (2*μ.E (fun x => flag (P x)))) := by
  have hs : ∀ f : Fin M → X, Real.exp (freq f P) =
      ∏ i, Real.exp (flag (P (f i))) := by
    intro f
    rw [← Real.exp_sum,sum_flags]
    rfl
  simp_rw [hs]
  rw [μ.same _ (fun x => Real.exp (flag (P x))),card_univ,Fintype.card_fin,
    Real.exp_nat_mul]
  apply pow_le_pow_left₀ (μ.pos (fun _ => (Real.exp_pos _).le))
  refine le_trans (μ.mono (g := fun x => 2 * flag (P x) + 1) ?_) ?_
  · intro x
    by_cases h : P x
    · simp [h]; linarith [Real.exp_one_lt_three]
    · simp [h]
  rw [μ.plus (fun x => 2 * flag (P x)) (fun _ => 1),μ.mul,μ.const]
  exact Real.add_one_le_exp _

theorem freq_bound (μ : Typical.Boxes.Law X) (P : X → Prop)
    (hc : 4*M*μ.E (fun x => flag (P x)) ≤ (t:ℝ)) :
    (μ.iid (Fin M)).E (fun f => flag (t < freq f P)) ≤ Real.exp (-(t:ℝ)/2) := by
  let ν := μ.iid (Fin M)
  refine le_trans (ν.mono (g := fun f => Real.exp (-(t:ℝ)) * Real.exp (freq f P)) ?_) ?_
  · intro f
    by_cases h : t < freq f P
    · rw [yes h,← Real.exp_add]
      apply Real.one_le_exp
      rw [add_comm, ← sub_eq_add_neg]; exact sub_nonneg.mpr (by exact_mod_cast h.le)
    · rw [no h]; positivity
  rw [ν.mul]
  refine le_trans (mul_le_mul_of_nonneg_left (freq_exp μ P) (Real.exp_pos _).le) ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith

theorem some_good (μ : Typical.Boxes.Law X) {J : Type} (D : Finset J)
    (f : J → X → Prop) (p : J → ℝ)
    (h : ∀ i ∈ D, μ.E (fun x => flag (f i x)) ≤ p i)
    (hp : ∑ i ∈ D, p i < 1) : ∃ x, ∀ i ∈ D, ¬f i x := by
  obtain ⟨x,hx⟩ := μ.find_small (fun x => ∑ i ∈ D, flag (f i x))
  rw [μ.sum _ (fun i x => flag (f i x))] at hx
  refine ⟨x,fun i hi hf => ?_⟩
  have ha := single_le_sum (fun j (_ : j ∈ D) => flag_nn (f j x)) hi
  rw [yes hf] at ha
  exact (not_lt.mpr (ha.trans (hx.trans (sum_le_sum h)))) hp

end
end Flagship.Binary
