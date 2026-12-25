import SpectrumBound
import SpectrumStrict

/-!
# The largest feasible number of distinct columns
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

def index (r : ℕ) (T : ℝ) : ℕ := sSup {n | Feasible r T n}

theorem bounded_index (r : ℕ) (hT : 0 ≤ T) : BddAbove {n | Feasible r T n} := by
  let t := max 128 (onset r T (1/8))
  exact ⟨⌈2 * exp (t/8)⌉₊,fun _ hn =>
    (size_bound hn hT (le_max_left _ _) (le_max_right _ _)).le⟩

theorem realize (hr : 1 ≤ r) (hT : 0 ≤ T) : Feasible r T (index r T) :=
  Nat.sSup_mem (s:={n | Feasible r T n}) ⟨1,feasible_one hr hT⟩ (bounded_index r hT)

theorem le_index (hT : 0 ≤ T) (hn : Feasible r T n) : n ≤ index r T :=
  le_csSup (bounded_index r hT) hn

theorem index_pos (hr : 1 ≤ r) (hT : 0 ≤ T) : 1 ≤ index r T :=
  le_index hT (feasible_one hr hT)

theorem maximal (r : ℕ) (hT : 0 ≤ T) : ¬ Feasible r T (index r T + 1) :=
  fun hn => Nat.not_succ_le_self _ (le_index hT hn)

theorem feasible_lower (ht : 0 < t) (hT : 0 < T) (strict : Bool) (hn : Feasible r T n) :
    (n:ℝ) ≤ exp (t*T) * worst r T t strict + (n:ℝ)^2 * exp (-(t/4)) := by
  obtain ⟨u,hw,hf,hs,hc⟩ := hn
  have h := embed hw (model_rank r n) hc ht hT strict
  exact (column_lower hw ht.le hf hs (le_refl n) r).trans
    (add_le_add (mul_le_mul_of_nonneg_left h (exp_pos _).le) le_rfl)

end
end Flagship.Containers.Routing.Precision.Spectrum
