import PivotGridLoss

/-!
# Passing from the matching estimate to availability in a hypergraph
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


def logMargin (n k : ℕ) (x : ℝ) := (1+x)*meanUnit n k
def gridRisk (n b : ℕ) (z : ℝ) :=
  Universality.scale n * (4*(b:ℝ)+1) * (4*((1/2:ℝ)^(-z)*rate n z))

theorem risk_vanish (hz : 0 < z) (b : ℕ) :
    Tendsto (fun n => gridRisk n b z) atTop (𝓝 0) := by
  have h := (scale_vanish hz).mul_const ((4*(b:ℝ)+1)*4*(1/2:ℝ)^(-z))
  rw [zero_mul] at h
  convert h using 1
  funext n
  unfold gridRisk
  ring

theorem half_grid (hs : s ∈ grid n d b a) (ha : a ≤ 1/2) :
    2*s ≤ n := by
  have ht : 2*(s:ℝ) ≤ n := by
    linarith [(grid_residue hs).2.1,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) n)]
  exact_mod_cast ht

theorem matching_grid (hk : MatchingInput (Δ+1)) (ha : 0 < a) (ha' : a ≤ 1/2)
    (hx : 0 < x) (hy : 2*a*Δ*(1+x) ≤ x/2) :
    ∃ z > (0:ℝ), ∀ b : ℕ, ∀ᶠ n : ℕ in atTop,
      0 ≤ logMargin n Δ x → logMargin n Δ x ≤ 1 →
       coin (layer n (Δ+1)) (logMargin n Δ x)
        (fun R => mark (¬stocked (packed R) (Δ+1) b a)) ≤ gridRisk n b z := by
  obtain ⟨z,hz,N,hN⟩ := hk (x/2) (by positivity)
  refine ⟨z,hz,fun b => ?_⟩
  filter_upwards [eventually_ge_atTop (2*(N+Δ+1))] with n hn
  intro hp hp'
  refine grid_loss hp hp' (mul_nonneg (by positivity)
    (rate_pos (by omega) z).le) ?_
  intro s hs U hu
  have ht := half_grid hs ha'
  have h₀ : (univ \ U).card = n-s := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      (mem_powersetCard.mp hu).2]
  have hd : Δ+1 ∣ (univ \ U).card := by
    obtain ⟨t,h⟩ := (grid_residue hs).2.2
    exact ⟨t,by rw [h₀,←h,Nat.add_sub_cancel_left,mul_comm]⟩
  have ht' := threshold_after (show 2 ≤ n by omega) (show Δ+1 ≤ n-s by omega)
    (grid_residue hs).2.1 ha hx hy
  refine (hN n _ (by omega) hd _ hp hp' (by rw [h₀];exact ht')).trans ?_
  rw [h₀,rate,rate,←Real.mul_rpow (by norm_num) (by positivity)]
  have hi : (2:ℝ)*s ≤ n := by exact_mod_cast ht
  have : 0 < n := by omega
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
  rw [Nat.cast_sub (by omega)]
  linarith

end
end Flagship.Containers.Routing.Universality.Pivot
