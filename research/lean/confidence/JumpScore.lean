import JumpZone
import JumpMerge

/-!
# Scores of all retained columns at a center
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
def gapAt (m : ℕ) (T : ℝ) := ((m:ℝ)+1)-m*T

theorem fan_score {C : Fin (m+2) → Finset V} {e : Fin (m+2) → ℝ}
    {R : ℝ} (hw : ∀ z, 0 < w z) (hm : 2 ≤ m)
    (hr : ranked H W (m+1)) (hc : Costly H w (T-R))
    (hf : Fan m w C) (hp : ∀ i, Hits (singles (C i)) H)
    (he : ∀ i, 0 ≤ e i) (hs : ∀ i, e i ≤ δ)
    (hu : ∀ i, mass w (C i) ≤ T+e i)
    (htotal : (∑ i, (mass w (C i) - (T-R))) = ∑ i, e i)
    (hR : 0 ≤ R) (hd : Zone m δ) (ht : 6 ≤ t) :
    (∑ i, exp (-(t*e i))) ≤ ((m:ℝ)+1) + exp (-(t*gapAt m T)) := by
  obtain ⟨o,h⟩ := hf
  let L := univ.erase o
  have ho := mem_univ o
  have hL : L.card = m+1 := by simp [L]
  let v (i) := mass w (C i) - (T-R)
  have h₁ (i) : 0 ≤ v i := sub_nonneg.mpr ((hc _ (hp i)).trans_eq (sites_price _ _))
  have h₂ (i) : v i ≤ e i + R := by unfold v; linarith only [hu i]
  have h₃ : (∑ i, e i) ≤ 1/1000 := by
    have hg := sum_le_sum (s:=univ) fun i _ => hs i
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hg
    push_cast at hg
    linarith only [hg,hd.sum]
  have h₄ : v o+(∑ i ∈ L, v i) = e o+(∑ i ∈ L, e i) := by
    rw [add_comm,add_comm (e o)]
    exact (sum_erase_add _ v ho).trans (htotal.trans (sum_erase_add _ e ho).symm)
  have h₅ : v o+(∑ i ∈ L, v i) ≤ 1/1000 := by
    rw [add_comm,sum_erase_add _ v ho,htotal]
    exact h₃
  have h₆ : 0 ≤ ∑ i ∈ L, v i := sum_nonneg fun i _ => h₁ i
  have h₇ : (∑ i ∈ L, v i) ≤ 1/1000 := by linarith only [h₅,h₁ o]
  have h₈ := cost_bound hw hm hL hr hc (hp o) (fun i _ => hp i) h
    (v:=v o) rfl (U:=∑ i ∈ L, v i) rfl (by linarith only [h₅,h₆]) h₇
  have h₉ : (∑ i ∈ L, v i) ≤ (∑ i ∈ L, e i)+((m:ℝ)+1)*R := by
    have hh := sum_le_sum (s:=L) fun i _ => h₂ i
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,hL,Nat.cast_succ] at hh
    exact hh
  have ho' : ((m:ℝ)+1)*e o ≤ 1/1000 := by
    linarith only [mul_le_mul_of_nonneg_left (hs o) (by positivity : 0 ≤ (m:ℝ)+1),
      hd.sum,hd.pos]
  have hb := absorb (by exact_mod_cast hm : 2 ≤ (m:ℝ)) hR h₆ h₇ (he o) ho' (h₂ o) h₉ h₄ h₈
  have hh := merge_cost ht (L:=L) (u:=e) (fun i _ => he i) (he o) hb
  rw [hL,Nat.cast_succ] at hh
  rw [←sum_erase_add _ _ ho,add_comm]
  exact hh

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
