import LogRankRescale

/-!
# Relative error schedule for the rank induction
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

def roomLeft (P p a δ : ℝ) (n : ℕ) := P*(1-δ/4) + (n:ℝ)*draw a ≤ p

def budget (P δ : ℝ) := P*(5/8-3*δ/16)

def surcharge (δ : ℝ) (k : ℕ) := 1+δ*(allowance k-allowance 1)

theorem budget_pos (hp : 0 < P) (hd : δ ≤ 1) : 0 < budget P δ :=
  mul_pos hp (by linarith)

theorem budget_le (hp : 0 < P) (hd : 0 < δ) : budget P δ ≤ P :=
  mul_le_of_le_one_right hp.le (by linarith)

theorem surcharge_nn (hd : 0 < δ) (hk : 0 < k) : 0 ≤ surcharge δ k := by
  have hh : (2:ℝ)^2 ≤ 2^(k+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hm : 0 ≤ allowance k - allowance 1 := by
    unfold allowance
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2^2) hh]
  unfold surcharge
  positivity

theorem surcharge_step (hd : 0 < δ) (hk : 0 < k) :
    surcharge δ k + δ/2^(k+2) ≤ surcharge δ (2*k) := by
  unfold surcharge
  have hh := mul_le_mul_of_nonneg_left (allowance_step hk) hd.le
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

theorem roomLeft.span (hr : roomLeft P p a δ n) (ht : Room P p) (hd : δ ≤ 1) :
    Span P p a n := by
  unfold Span
  unfold roomLeft at hr
  linarith [mul_le_mul_of_nonneg_left hd ht.pos.le]

theorem roomLeft.next (hr : roomLeft P p a δ (n+1)) (ht : Room P p)
    (hd : δ ≤ 1) (ha : 0 < a) : roomLeft P (remProb p (draw a)) a δ n := by
  obtain ⟨_,hs,_,_⟩ := (hr.span ht hd).step ht ha
  unfold roomLeft at hr ⊢
  rw [Nat.cast_add,Nat.cast_one] at hr
  linarith [hs.total,mul_pos hs.fst hs.snd]

variable [DecidableEq V]

def RateBound (W : Finset V) (P a δ : ℝ) (n k : ℕ) :=
  ∀ ⦃K : Graph V⦄ ⦃p : ℝ⦄ ⦃f : Finset V → ℝ⦄ ⦃H : Graph V⦄ ⦃x : ℝ⦄,
    Trial W P p K f → roomLeft P p a δ n → ranked H W k → (∀ X ∈ K, Legal H X) →
      Heavy (δ*a) x H → budget P δ*x ≤ (δ*a)*surcharge δ k*action W P p K f

end
end Flagship.Containers.Routing.Erasure
