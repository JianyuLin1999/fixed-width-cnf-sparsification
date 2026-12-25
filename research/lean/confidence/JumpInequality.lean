import JumpTotal

/-!
# All-rank estimate for excess costs near the first jump
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Onset
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable {L R S₀ : Finset I} {i₀ j₀ : I} {u : I → ℝ} {f g : Finset I → ℝ}
theorem cost_bound {C : I → Finset V} {v U : ℝ} (hw : ∀ z, 0 < w z) (hm : 2 ≤ m)
    (hk : L.card = m+1) (hr : ranked H W (m+1)) (hc : Costly H w T)
    (hb : Hits (singles B) H) (hh : ∀ i ∈ L, Hits (singles (C i)) H)
    (hl : Light w L (outer B C) ε)
    (hB : mass w B - T = v) (hU : U = ∑ i ∈ L, (mass w (C i)-T))
    (hv : v ≤ 1/1000) (hu : U ≤ 1/1000) :
    ((m:ℝ)+1)-m*T ≤ v+U+6*v*U := by
  have hv₀ : 0 ≤ v := hB ▸ sub_nonneg.mpr ((hc _ hb).trans_eq (sites_price _ _))
  have hi (i) (hi : i ∈ L) : T ≤ mass w (C i) :=
    (hc _ (hh i hi)).trans_eq (sites_price _ _)
  have hu₀ : 0 ≤ U := by
    rw [hU]
    exact sum_nonneg fun i h => sub_nonneg.mpr (hi _ h)
  by_cases ht : (m:ℝ)*(T-1) ≤ 1-v
  · obtain ⟨i,hi',ha⟩ := exists_max_image L (cut w B C) (card_pos.mp (by omega))
    have h : LocalData w B C L m T v U (cut w B C i) ε :=
      ⟨hw,hl,hk,by linarith,hi,hU,ha,hv₀,by linarith,ht⟩
    exact h.total_bound hm hi' rfl hc hb hh (by rw [hk]; exact hr) hv hu
  linarith only [lt_of_not_ge ht,hu₀,mul_nonneg hv₀ hu₀]

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
