import BendLedger

/-!
# Absorption of the perturbation into the spectral rounding bound
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T K ε η μ τ : ℝ}

def allowance (K : ℝ) := 8*K^2 + (2+K)*(20*(1+2*K))

def increment (K : ℝ) :=
  min (min (1/(4*K^2)) (spare K/(512*K^4)))
    (min (1/(2+K)) ((spare K*evidence K/8)/allowance K))

theorem increment_pos (hk : 0 < K) : 0 < increment K := by
  have := spare_pos hk
  have := evidence_pos hk
  unfold increment allowance
  positivity

theorem small_at (ht : Regime K t) (ha : 0 ≤ a) (ha' : a ≤ t) :
    Small K (increment K*(t-a)) := by
  have hk := ht.pos
  have hp := increment_pos hk
  have hb : increment K*(t-a) ≤ increment K*K :=
    mul_le_mul_of_nonneg_left (by linarith [ht.high]) hp.le
  have hl : increment K ≤ min (1/(4*K^2)) (spare K/(512*K^4)) := min_le_left _ _
  refine ⟨mul_nonneg hp.le (sub_nonneg.mpr ha'),hb.trans (le_div_iff₀
    (by positivity) |>.mpr ?_),?_⟩
  · linarith only [(le_div_iff₀ (by positivity)).mp (hl.trans (min_le_left _ _))]
  linarith only [(le_div_iff₀ (by positivity)).mp (hl.trans (min_le_right _ _)),
    mul_le_mul_of_nonneg_left hb (show 0 ≤ 512*K^3 by positivity)]

theorem absorb (ht : Regime K t) (ha : 0 ≤ a) (hτ : T ≤ τ)
    (hd : 0 ≤ d) (hg : gap τ ≤ 20*(1+2*K)*d)
    (hs : 2*τ + spare K*evidence K/8*d ≤ (2+rate t 1)*x + 8*K*(increment K*(t-a))*d) :
    2/(2+rate t 1)*T + increment K*gap T ≤ x := by
  have hk := ht.pos
  have hp := increment_pos hk
  have h₀ := rate_pos ht.time zero_le_one
  have hc : 0 < 2+rate t 1 := by positivity
  have hl : increment K ≤ min (1/(2+K)) ((spare K*evidence K/8)/allowance K) :=
    min_le_right _ _
  have h₁ := (le_div_iff₀ (show 0 < 2+K by positivity)).mp (hl.trans (min_le_left _ _))
  have h₂ := (le_div_iff₀ (show 0 < allowance K by unfold allowance; positivity)).mp
    (hl.trans (min_le_right _ _))
  have h₃ := gap_lip T τ
  rw [abs_of_nonpos (sub_nonpos.mpr hτ)] at h₃
  have h₄ : gap T ≤ 20*(1+2*K)*d + (τ-T) := by linarith only [h₃,hg]
  have h₅ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ (2+K)*increment K by positivity)
  have h₇ := mul_le_mul_of_nonneg_right ht.discount (mul_nonneg hp.le (gap_nn T))
  have he := mul_le_mul_of_nonneg_right (show t-a ≤ K by linarith only [ht.high,ha])
    (show 0 ≤ 8*K*increment K*d by positivity)
  apply le_of_mul_le_mul_left _ hc
  rw [mul_add,←mul_assoc,mul_div_cancel₀ _ hc.ne']
  unfold allowance at h₂
  linarith only [hs,hτ,h₅,h₇,he,mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hτ),
    mul_le_mul_of_nonneg_right h₂ hd]

theorem higher (hr : ranked H W 2) (hw : ∀ v, 0 < w v) (hc : Costly H w T)
    (ht : Regime K t) (ha : 0 ≤ a) (ha' : a ≤ t)
    (h : Tolerant H W w t (increment K*(t-a))) :
    2/(2+rate t 1)*T + increment K*gap T ≤ speed H W w t := by
  have he := small_at ht ha ha'
  obtain ⟨G,hg,ho⟩ := optimum hr.base hw
  have hi := price_gap hr (h.forced hr.base hw ht he) hw hg ho
    (by have := ht.pos; positivity) (h.bound hr.base hw ht he)
  exact absorb ht ha (hc G (to_hits hg)) (defects_nn hw H W) hi (paid_slack hr hw ho ht he h)

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
