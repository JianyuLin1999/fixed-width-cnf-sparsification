import PinScale

/-!
# Simultaneous moment requirements for the selected images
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

namespace Pin
variable {Z X Y : Finset (Fin n)} {A₀ B₀ : Finset (Fin m)} {K L M c : ℕ} {Λ Γ : Finset (Host n)} {G₀ : Host n} {e : Fin n → Fin m}

variable {ν : Fin m → Fin r} {ι : Fin r → Fin m} {π : Fin n → Fin r} {o : Fin m} {u₀ : Fin r} {I I' : Finset (Ticket n r)}

variable {o₀ v₀ : Fin n} {R Q : Finset (Fin n → Fin n)} {𝒜 : Host n}

variable {τ : Fin n → Fin n}

variable {σ : Fin m ↪ Fin n}

theorem root_event (ha : 0 < α) (hl' : 1 ≤ α * (L:ℝ)) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, RootScale n K L 0 (multiplier K) (momentLength K L)
      (factor α n) (Real.sqrt (factor α n)) := by
  let l := momentLength K L
  have hg := factor_grows ha
  filter_upwards [eventually_ge_atTop (2:ℕ),hg.eventually_gt_atTop 1,
    hg.eventually_ge_atTop (lowerScale K (multiplier K)),
    hg.eventually_ge_atTop (2*lowerScale K (multiplier K)*overlapCost K 1),
    hg.eventually_ge_atTop (((K:ℝ)*overlapCost K l * lowerScale K (multiplier K))^2),
    hg.eventually_ge_atTop ((7+2*(K:ℝ)+exponentCap K)*L)]
    with n hn hw h₁ h₂ h₃ h₄
  let ω := Universality.factor α n
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hw' : 0 < ω := lt_trans zero_lt_one hw
  have hu : (n:ℝ) ≤ ω^L := by
    unfold ω Universality.factor
    rw [←Real.rpow_mul_natCast (by positivity)]
    simpa using Real.rpow_le_rpow_of_exponent_le hn' hl'
  have hu' : (n:ℝ) ≤ (ω^8)^L := hu.trans
    (pow_le_pow_left₀ hw'.le (le_self_pow₀ hw.le (by decide)) _)
  have he : ω ≤ ω^4 := le_self_pow₀ hw.le (by decide)
  have hq : Real.sqrt ω ^ 2 = ω := Real.sq_sqrt hw'.le
  let M := ⌈((K:ℝ)+1)*ω⌉₊
  have h₅ : (n:ℝ)^(1+(1+(1+exponentCap K))) ≤ Real.sqrt ω ^ l := by
    unfold l momentLength
    rw [pow_mul,pow_mul,hq]
    exact pow_le_pow_left₀ (by positivity) hu _
  refine ⟨hn,multiplier_pos K,hw.le,hq,Real.sqrt_pos.mpr hw',hu',h₅,h₁.trans he,h₂.trans he,
    ?_,Real.le_sqrt_of_sq_le h₃⟩
  have hm := log_room (by omega) hw hu (show M = ⌈((K:ℝ)+1)*ω⌉₊ from rfl) h₄
  refine le_trans ?_ hm
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg hn')
  rw [Nat.cast_zero]
  linarith [Nat.cast_nonneg (α:=ℝ) M]

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
