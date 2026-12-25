import SpectrumCap
import SpectrumZero

/-!
# The finite optimization problem with variable column sums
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

def Panel (r : ℕ) (T : ℝ) (n : ℕ) (u : Row n → ℝ) : Prop :=
  (∀ D, 0 ≤ u D ∧ u D ≤ T+1) ∧
    (∀ i j, i ≠ j → (1:ℝ)/4 ≤ ∑ D ∈ column i \ column j, u D) ∧
    Costly (model r n) u T

def score (T t : ℝ) (u : Row n → ℝ) :=
  ∑ i : Fin n, exp (-(t*((∑ D ∈ column i, u D)-T)))

def values (r k : ℕ) (T t : ℝ) : Set ℝ :=
  {x | ∃ n, 1 ≤ n ∧ n ≤ k ∧ ∃ u, Panel r T n u ∧ score T t u = x}

def envelope (r k : ℕ) (T t : ℝ) := sSup (values r k T t)

variable {u : Row n → ℝ}

theorem Panel.column (hu : Panel r T n u) (i : Fin n) :
    T ≤ ∑ D ∈ column i, u D := by
  have h := hu.2.2 _ (column_hits r i)
  rwa [sites_price] at h

theorem Panel.base (hr : 1 ≤ r) (hT : 0 ≤ T) :
    Panel r T 1 (fun _ => T) := by
  refine ⟨fun _ => ⟨hT,by linarith⟩,?_,one_price hr hT⟩
  exact fun _ _ h => (h (Subsingleton.elim _ _)).elim

theorem Panel.upper (hu : Panel r T n u) (ht : 0 ≤ t) :
    score T t u ≤ n := by
  unfold score
  refine (sum_le_sum (g:=fun _ => (1:ℝ)) (fun i _ =>
    exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht (sub_nonneg.mpr (hu.column i)))))).trans ?_
  simp

theorem values_bounded (ht : 0 ≤ t) (r k : ℕ) (T : ℝ) :
    BddAbove (values r k T t) := by
  refine ⟨(k:ℝ),?_⟩
  rintro _ ⟨n,_,hn,u,hu,rfl⟩
  exact (hu.upper ht).trans (by exact_mod_cast hn)

theorem Panel.score_le (hu : Panel r T n u) (hn : 1 ≤ n) (hk : n ≤ k) (ht : 0 ≤ t) :
    score T t u ≤ envelope r k T t :=
  le_csSup (values_bounded ht r k T) ⟨n,hn,hk,u,hu,rfl⟩

theorem envelope_nn (hr : 1 ≤ r) (hT : 0 ≤ T) (hk : 1 ≤ k) (ht : 0 ≤ t) :
    0 ≤ envelope r k T t :=
  le_trans (sum_nonneg (fun _ _ => (exp_pos _).le))
    ((Panel.base hr hT).score_le le_rfl hk ht)

end
end Flagship.Containers.Routing.Precision.Spectrum
