import JumpScore
import SpectrumRestore

/-!
# Restoring the price across all columns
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
theorem family_cost {f g : Fin (m+2) → Finset V} {J : Fin (m+2) → Graph V} {e : Fin (m+2) → ℝ}
    (hm : 2 ≤ m) (hw : ∀ v, 0 < w v) (hr : ranked H W (m+1)) (hc : Costly H w T)
    (hd : Zone m δ) (hl : theta m -δ ≤ T) (hu : T ≤ theta m )
    (hf : ∀ i, Reserve H W w T ((m:ℝ)+2) (g i) (f i) (J i) (e i))
    (hn : ∀ i, T-δ ≤ mass w (g i)) (he : ∀ i, e i ≤ δ)
    (hs : ∀ i j, i ≠ j → 1/2-2*δ ≤ mass w (g i \ g j)) (ht : 6 ≤ t) :
    (∑ i, exp (-(t*e i))) ≤ ((m:ℝ)+1) + exp (-(t*gapAt m T)) := by
  let R := ∑ i, Fragments.price w (J i)
  have hb : (1:ℝ) ≤ (m:ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  have h₁ (i) := (hf i).nonneg hw hc hb
  have h₂ (i) := (hf i).limit hw hb
  have hR : 0 ≤ R := sum_nonneg fun _ _ => nn hw _
  have hR' : R ≤ 2*δ := by
    have hh := sum_le_sum (s:=univ) fun i _ => ((hf i).paid hw hc).trans (he i)
    rw [←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    push_cast at hh
    apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ)+1 by positivity)
    unfold R
    linarith only [hh,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hd.pos.le]
  have htotal : (∑ i, (mass w (f i) - (T-R))) = ∑ i, e i := by
    have h := sum_congr (rfl : (univ : Finset (Fin (m+2))) = univ)
      (fun i _ => (hf i).total)
    rw [sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul] at h
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold R
    push_cast at h ⊢
    linarith only [h]
  obtain ⟨K,hk,hc',hp⟩ := common_graph hw hr hc (fun i => (hf i).hits)
  have hn' (i) : Near K W w (T-R) (4*δ) (f i) := by
    apply near_pure (hf i).base _ _ (hp i) (by linarith [hd.pos])
    · linarith only [mass_mono hw (hf i).sub,hn i,hR,hd.pos]
    linarith only [h₂ i,he i,hR',hd.pos]
  have hgap := reserve_gap hw hb hf hn he hs (by linarith [hd.small])
  have h₀ := hd.shape hw hk hc' (by change theta m -3*δ ≤ T-R; linarith)
    (by change T-R ≤ theta m ; linarith) hn' hgap
  exact fan_score hw hm hk hc' h₀ hp h₁ he h₂ htotal hR hd ht

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
