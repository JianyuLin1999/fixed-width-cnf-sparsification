import LogRankRate

/-!
# A first order lower bound for the selected entropy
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

theorem room_start (ha : 0 < a) (hl : scale r*a ≤ P*δ) :
    roomLeft P P a δ (Nat.clog 2 r) := by
  have hh := mul_le_mul_of_nonneg_right
    (le_max_right (1:ℝ) (Nat.clog 2 r : ℝ)) ha.le
  unfold scale at hl
  unfold roomLeft draw
  linarith

theorem surcharge_cap (hd : 0 < δ) (k : ℕ) : surcharge δ k ≤ 1 + δ/4 := by
  have hh : allowance k - allowance 1 ≤ 1/4 := by
    have h : allowance 1 = 11/4 := by norm_num [allowance]
    linarith [allowance_le k]
  unfold surcharge
  linarith only [mul_le_mul_of_nonneg_left hh hd.le]

theorem remove_surcharge (hd : 0 < δ) (hd' : δ ≤ 1) (hp : 0 < P) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : budget P δ * x ≤ y * surcharge δ k) :
    (5/8 - 3*δ/8)*P*x ≤ y := by
  have h₁ := he.trans (mul_le_mul_of_nonneg_left (surcharge_cap hd k) hy)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ 1-δ/4)
  unfold budget at h₂
  linarith only [h₂,mul_nonneg (sq_nonneg δ) hy,
    mul_nonneg (sq_nonneg δ) (mul_nonneg hp.le hx),mul_nonneg hd.le (mul_nonneg hp.le hx)]

variable [DecidableEq V]

theorem action_rate (hr : ranked H W r) (hq : 0 < q) (hp : Room P P)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hl : scale r*q ≤ P*δ^2)
    (hx : 0 ≤ x) (hh : Heavy q x H) (ht : Trial W P P K f) (hs : ∀ X ∈ K, Legal H X) :
    (5/8 - 3*δ/8)*P*x ≤ q*action W P P K f := by
  let a := q/δ
  have ha : 0 < a := div_pos hq hd
  have he : δ*a = q := mul_div_cancel₀ _ hd.ne'
  have hs' : scale r*a ≤ P*δ := by
    rw [show a = q/δ from rfl,←mul_div_assoc,div_le_iff₀ hd]
    linarith
  have hg : ranked H W (2^Nat.clog 2 r) := fun E hm =>
    ⟨(hr E hm).1,(hr E hm).2.1,(hr E hm).2.2.trans (Nat.le_pow_clog (by norm_num) _)⟩
  have hd₀ := rate_power W P ha hd hd' _ ht (room_start ha hs') hg hs
    (x:=x) (by rwa [he])
  rw [he,mul_right_comm q] at hd₀
  exact remove_surcharge hd hd' hp.pos hx (mul_nonneg hq.le ht.nn) hd₀

end
end Flagship.Containers.Routing.Erasure
