import EraseCube

/-!
# A symmetric limit along dyadic powers
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

open Filter Topology

theorem halve_limit {A : ℝ → ℝ} (h₀ : A 0 = 0)
    (hd : DifferentiableAt ℝ A 0)
    (ha : ∀ z : ℝ, -1 ≤ z → z ≤ 1 → A z ≤ 2 * A (z/2)) :
    A 1 + A (-1) ≤ 0 := by
  let B := fun z : ℝ => A z + A (-z)
  have hb : HasDerivAt B 0 0 := by
    have h₁ := hd.hasDerivAt
    have h₂ := (show HasDerivAt A (deriv A 0) (-(0:ℝ)) by simpa using h₁).comp
      (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg
    simpa [B,Function.comp_def] using! h₁.fun_add h₂
  let u := fun n : ℕ => ((1:ℝ)/2)^n
  have hp (n : ℕ) : 0 < u n := pow_pos (by norm_num) _
  have hy (n : ℕ) : u n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have he : Tendsto u atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      (Eventually.of_forall hp)
  have hl := hb.tendsto_slope_zero_right.comp he
  have hz : B 0 = 0 := by simp [B,h₀]
  simp only [Function.comp_def,zero_add,hz,sub_zero,smul_eq_mul] at hl
  change B 1 ≤ 0
  refine ge_of_tendsto hl (Eventually.of_forall fun n => ?_)
  rw [le_inv_mul_iff₀ (hp n)]
  induction n with
  | zero => simp [u]
  | succ n ih =>
    rw [show u (n+1) = u n/2 by simp [u,pow_succ];ring]
    have h₁ := ha (u n) (by linarith [hp n]) (hy n)
    have h₂ := ha (-(u n)) (by linarith [hy n]) (by linarith [hp n])
    rw [neg_div] at h₂
    unfold B at *
    linarith

end
end Flagship.Containers.Routing.Erasure
