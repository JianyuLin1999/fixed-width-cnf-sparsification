import CountStable

/-!
# A size-independent stability bound for optimum vertex covers
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}

open Dyad.Exact.Edit

/-- The members of the pure optimum family. A test attaining a
price need not consist of singleton tests. -/
def optimumCovers (H : Graph V) (W : Finset V) (w : V → ℝ) (T : ℝ) :=
  W.powerset.filter (Pure H W w T)

@[simp] theorem mem_optimumCovers :
    B ∈ optimumCovers H W w T ↔ Pure H W w T B := by
  rw [optimumCovers,mem_filter,mem_powerset]
  exact and_iff_right_of_imp fun h => h.1

theorem count_edit (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (hinj : Injective f) (ho : ∀ i, Pure H W w T (f i)) (J : Finset I) :
    (J.card:ℝ) ≤ (2:ℝ)^(T - rho H w W / 72) :=
  (edit_restricted hw hr hc hinj ho J).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (edit_whole hw H J))

theorem optimum_count (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T) :
    ((optimumCovers H W w T).card:ℝ) ≤ (2:ℝ)^(T - rho H w W / 72) := by
  let J := optimumCovers H W w T
  simpa [J] using count_edit hw hr hc
    (show Injective (fun i : ↥J => i.val) from Subtype.val_injective)
    (fun i => mem_optimumCovers.mp i.property) univ

theorem edit_of_count (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (hn : (2:ℝ)^(T-δ) ≤ ((optimumCovers H W w T).card:ℝ)) :
    rho H w W ≤ 72*δ := by
  have hu := (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)).mp
    (hn.trans (optimum_count hw hr hc))
  linarith

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
