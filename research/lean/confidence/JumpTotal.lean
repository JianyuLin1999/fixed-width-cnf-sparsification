import JumpBalance
import JumpOrder

/-!
# Total price lost when several tails change together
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
variable {C : I → Finset V} {v U A : ℝ}

omit [DecidableEq I] in
theorem center_total (hw : ∀ z, 0 < w z) (B : Finset V) (C : I → Finset V)
    (hk : L.card = m+1) (hb : mass w B = T+v) (hU : U = ∑ i ∈ L, (mass w (C i)-T)) :
    ((m:ℝ)+1)-m*T ≤ (∑ i ∈ L, cut w B C i)+mass w (remain B C L)+U-v := by
  have hh (i : I) (_ : i ∈ L) :
      mass w (C i ∩ B) ≤ (T-1) + cut w B C i + (mass w (C i)-T) := by
    have ht : 1-mass w (C i \ B) ≤ cut w B C i := le_max_right _ _
    linarith only [ht,mass_split (C i) B w]
  have h₁ := (shared_bound hw L C B).trans (sum_le_sum hh)
  rw [sum_add_distrib,←hU,sum_add_distrib,sum_const,nsmul_eq_mul,hk,Nat.cast_succ] at h₁
  unfold remain
  linarith only [h₁,hb,mass_split B (L.biUnion C) w]

theorem LocalData.total_bound (h : LocalData w B C L m T v U A ε)
    (hm : 2 ≤ m) (hi : i₀ ∈ L) (ha : cut w B C i₀ = A)
    (hc : Costly H w T) (hb : Hits (singles B) H)
    (hh : ∀ i ∈ L, Hits (singles (C i)) H) (hr : ranked H W L.card)
    (hv : v ≤ 1/1000) (hu : U ≤ 1/1000) :
    ((m:ℝ)+1)-m*T ≤ v+U+6*v*U := by
  let X := ∑ i ∈ L, cut w B C i
  let y := X / ((m:ℝ)+1)
  have hm' : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have h₁ : 0 ≤ X := sum_nonneg fun _ _ => saving_nonneg _ _
  have h₂ : X ≤ ((m:ℝ)+1)*A := by
    have ht := sum_le_sum h.cap
    rw [sum_const,nsmul_eq_mul,h.count,Nat.cast_succ] at ht
    exact ht
  have h₃ : A ≤ ε := by
    rw [←ha]
    exact max_le h.light.pos.le (by linarith only [h.light.large i₀ hi])
  have h₄ : ((m:ℝ)+1)^2 * A ≤ 1/1000 := by
    have ht := h.light.small
    rw [h.count,Nat.cast_succ] at ht
    exact (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans ht
  have h₅ : X ≤ 1/1000 := by
    have ht := tiny h.light.pos.le h.light.small
    rw [h.count,Nat.cast_succ] at ht
    exact h₂.trans ((mul_le_mul_of_nonneg_left h₃ (by positivity)).trans ht)
  have hy : 0 ≤ y := by unfold y; positivity
  have hy' : y ≤ A := (div_le_iff₀' (by positivity)).mpr h₂
  have hx : X = ((m:ℝ)+1)*y := by unfold y; field_simp
  have h₆ := h.full (by omega) hi ha hc hb hh hr
  have h₇ := replace_max hm' hv hy hy' h₄ (mass w (remain B C L)) U X
  rw [←hx] at h₇
  have h₈ := balanced h.nonneg hm' h.low hv hu (mass_nn h.pos _) hy hx h₅ (h₇.trans h₆)
  have h₉ := center_total h.pos B C h.count h.base h.total
  unfold X at h₈
  linarith only [h₈,h₉]

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
