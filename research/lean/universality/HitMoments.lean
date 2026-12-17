import HitTrialBound

/-!
# Window moments in the deletion inequality
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

namespace Hit

open OrderLaw
variable {R Q : Finset (Host n)}

theorem avgZ_limit (hΔ : 2 ≤ Δ) (x : ℝ) :
    Tendsto (fun n => avgZ n Δ (window n Δ x)) atTop (𝓝 (Real.exp (-x))) := by
  simpa [avgZ,binPrice,monoTerm] using window_moments hΔ x 1

theorem avgZ_anti (hp : 0 ≤ p) (hq : p ≤ q) (hu : q ≤ 1) (n Δ : ℕ) :
    avgZ n Δ q ≤ avgZ n Δ p := by
  apply coin_decreasing hp hq hu
  intro B G h
  exact Nat.cast_le.mpr (card_le_card (hit_more h Δ))

theorem ordinary_zero (hi : HKMP Δ) (ha : 0 < a) (ha' : a < 1) :
    Tendsto (fun n => ordinaryRate (n-oneSize n (Δ+1) a) Δ) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro x hx
    refine Eventually.of_forall fun n => hx.trans_le ?_
    rw [ordinaryRate,←mean_const (pairs (n-oneSize n (Δ+1) a)) 0]
    exact mean_order fun R _ => mark_nonneg _
  intro x hx
  have hd : 0 < Δ+1 := Nat.succ_pos Δ
  filter_upwards [(leftover ha ha' hd).eventually (hi (x/2) (by linarith)),
    chunk_residue ha hd ha'] with n hn hs
  obtain ⟨t,ht⟩ := hs.2
  exact lt_of_le_of_lt (hn ⟨t,by rw [mul_comm];omega⟩) (by linarith)

theorem deficit_pos (hp : 0 ≤ p) (hu : p ≤ 1) (n Δ k : ℕ) :
    0 ≤ deficitRate n Δ k p := by
  rw [deficitRate,trial,←coin_fixed (pairs n) p 0]
  refine coin_mono hp hu fun _ _ => ?_
  rw [←mean_const (pairs n) 0]
  exact mean_order fun _ _ => mark_nonneg _

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
