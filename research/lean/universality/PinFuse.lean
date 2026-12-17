import PinAll

/-!
# A single independent reserve suffices for the nondivisible case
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

def loss (n : ℕ) := (1:ℝ)/n + slack n

theorem fuse (hp : Scheme n k K L (Δ+1) Δ D b (rho (Δ+1)) α η x y)
    (ha : source G (Δ+1) v k) (hx : ¬(Δ+1) ∣ n)
    (hn : 2*K ≤ n) (hs : RootScale n K L 0 (multiplier K) l (factor y n) a)
    (hq : strength (rho (Δ+1)) y n + rate n (α+η) ≤ q) (hu : q ≤ 1) :
    (coin (pairs n) q fun A => bad Δ (G ∪ A)) ≤ loss n := by
  let u := strength (rho (Δ+1)) y n
  let w := rate n (α+η)
  have hn' := Nat.zero_lt_of_lt v.isLt
  have hw : 0 < w := rate_pos hn' _
  have hu' : 0 < u := by unfold u strength;positivity
  have hf : u ≤ 1 := (le_add_of_nonneg_right hw.le).trans (hq.trans hu)
  have h₁ : u+w-u*w ≤ q := (sub_le_self _ (mul_nonneg hu'.le hw.le)).trans hq
  have h₂ : 0 ≤ u+w-u*w := by linarith [mul_le_mul_of_nonneg_right hf hw.le]
  have h₃ : Antitone (fun A => bad Δ (G ∪ A)) :=
    fun _ _ h => bad_anti _ _ (union_subset_union (Subset.refl G) h)
  refine (coin_decreasing h₂ h₁ hu h₃ (pairs n)).trans ?_
  rw [←coin_union,loss]
  have ht := all_supply hu' hf hs hn G (Δ+1) v
  unfold typical at ht
  rw [pow_one] at ht
  refine le_trans ?_ (add_le_add_left ht _)
  conv_rhs => rhs; rw [←coin_fixed (pairs n) u (slack n)]
  rw [←coin_plus]
  refine coin_mono hu'.le hf fun A _ => ?_
  by_cases h : ∀ s ∈ range n, supply G (Δ+1) v K L s (factor y n) u A
  · rw [mark_false (not_not.mpr h),zero_add]
    exact after_sample hp ha hx h
  rw [mark_true h]
  refine le_trans (b:=coin (pairs n) w (fun _ => 1)) (coin_mono hw.le hp.prob
    (fun _ _ => mark_upper _)) ?_
  rw [coin_fixed]
  exact le_add_of_nonneg_right (slack_pos _).le

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
