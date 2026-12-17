import AnchorTransfer

/-!
# Polynomial slack suffices for all finite parameters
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

variable {K L M c : ℕ} {X Y Z : Finset (Fin n)} {e e' : Fin n → Fin n}
variable {R Q : Finset (Fin n → Fin n)} {o v' r' t' : Fin n}

def momentLength (K L : ℕ) := 2*L*(1+(1+(1+exponentCap K)))

theorem log_room (hn : 0 < n) (hu : 1 < ω) (hl : (n:ℝ) ≤ ω^L)
    (hm : M = ⌈((K:ℝ)+1)*ω⌉₊)
    (h : (7+2*(K:ℝ)+exponentCap K)*L ≤ ω) :
    ((1+2*(M:ℝ)+((exponentCap K:ℝ)+2))*Real.log n) ≤ ω^4 := by
  have hw : 0 < ω := by linarith
  have he : (M:ℝ) ≤ ((K:ℝ)+1)*ω+1 := by
    rw [hm]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have h₁ := Real.log_le_log (by positivity) hl
  rw [Real.log_pow] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (Real.log_le_self hw.le) (Nat.cast_nonneg _))
  have h₃ : 1+2*(M:ℝ)+(exponentCap K+2) ≤ (7+2*(K:ℝ)+exponentCap K)*ω := by
    linarith [le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) (exponentCap K)) hu.le]
  refine (mul_le_mul h₃ h₂ (Real.log_nonneg (by exact_mod_cast hn)) (by positivity)).trans ?_
  refine le_trans ?_ (pow_le_pow_right₀ hu.le (by decide : 3 ≤ 4))
  linarith [mul_le_mul_of_nonneg_right h (sq_nonneg ω)]

theorem event_scale (ha : 0 < α) (hl : 0 < L) (hl' : 1 ≤ α*L) (Δ : ℕ) :
    ∀ᶠ n in atTop, ∃ K D M l, EmbeddingScale n Δ K L D M l (Universality.factor α n)
      (Real.sqrt (Universality.factor α n)) := by
  let K := zoneBound Δ L
  let D := 4*L*K+1
  let l := momentLength K L
  have hg := factor_grows ha
  filter_upwards [eventually_ge_atTop (2:ℕ), eventually_ge_atTop (8*L*(K+1)),
    hg.eventually_gt_atTop 1, hg.eventually_ge_atTop ((8:ℝ)*L*((K:ℝ)+1)),
    hg.eventually_ge_atTop ((2:ℝ)*K),hg.eventually_gt_atTop ((K:ℝ)*expansion Δ L K D),
    hg.eventually_ge_atTop (anchorMargin Δ),hg.eventually_ge_atTop (lowerScale K (4*L)),
    hg.eventually_ge_atTop (2*lowerScale K (4*L)*overlapCost K 1),
    hg.eventually_ge_atTop (((K:ℝ)*overlapCost K l * lowerScale K (4*L))^2),
    hg.eventually_ge_atTop ((7+2*(K:ℝ)+exponentCap K)*L)]
    with n hn hm hw hc ht hs hr h₁ h₂ h₃ h₄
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
  have h₆ : RootScale n K L M (4*L) l ω (Real.sqrt ω) :=
    ⟨hn,by omega,hw.le,hq,Real.sqrt_pos.mpr hw',hu',h₅,h₁.trans he,h₂.trans he,
      log_room (by omega) hw hu rfl h₄,Real.le_sqrt_of_sq_le h₃⟩
  exact ⟨K,D,M,l,h₆,hl,hm,hc,hu,hw,le_rfl,Nat.le_succ _,by unfold D;omega,ht,hs,Nat.le_ceil _,hr⟩

end
end Flagship.Containers.Routing.Universality.Pivot
