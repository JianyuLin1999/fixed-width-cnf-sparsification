import PinPlaces

/-!
# Uniform abundance of prescribed images before sampling edges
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

def multiplier (K : ℕ) := 16*(K+1)

theorem multiplier_pos (K : ℕ) : 1 ≤ multiplier K := by unfold multiplier;omega

theorem power_size (hj : 0 < j) (hk : j ≤ K) (hn : 2*K ≤ n) (v : Fin n) :
    n^(j-1) ≤ (2*(K+1))^K * (above j {v}).card := by
  rw [above_count v hj]
  have hp : n ≤ 2*(n-1+1-(j-1)) := by omega
  refine (Nat.pow_le_pow_left hp (j-1)).trans ?_
  rw [mul_pow]
  have hb := Nat.pow_sub_le_descFactorial (n-1) (j-1)
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hb
  have he : (j-1).factorial ≤ (K+1)^(j-1) :=
    (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)
  refine (Nat.mul_le_mul_left _ (hb.trans (Nat.mul_le_mul_right _ he))).trans ?_
  rw [←mul_assoc,←mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))

theorem landscape (ho : o₀ ∈ W) (hw : W.card ≤ K) (hn : 2*K ≤ n)
    (hs : 𝒜 ⊆ above W.card {v}) (hc : (above W.card {v}).card ≤ 8*𝒜.card) :
    n^W.card ≤ n * (multiplier K)^K * (selected W o₀ v 𝒜).card := by
  have hj := card_pos.mpr (show W.Nonempty from ⟨_,ho⟩)
  have hh := power_size hj hw hn v
  have h₁ := hc.trans (Nat.mul_le_mul_left 8 (placements ho hs))
  have h₂ : 8 ≤ 8^K := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < (8:ℕ)) (by omega : 1 ≤ K)
  have h₃ := hh.trans (Nat.mul_le_mul_left _ (h₁.trans (Nat.mul_le_mul_right _ h₂)))
  rw [←mul_assoc,←mul_pow,show 2*(K+1)*8 = multiplier K by unfold multiplier; ring] at h₃
  rw [mul_assoc]
  convert Nat.mul_le_mul_left n h₃ using 1
  rw [←pow_succ',Nat.sub_add_cancel hj]

theorem many_selected (ho : o₀ ∈ W) (hw : W.card ≤ K) (hn : 2*K ≤ n)
    (hs : 𝒜 ⊆ above W.card {v}) (hc : (above W.card {v}).card ≤ 8*𝒜.card)
    (C : Host n) (hp : 0 < p) :
    shapeMass W C p ≤ n * (multiplier K:ℝ)^K * (p^C.card * (selected W o₀ v 𝒜).card) := by
  have hh : (n:ℝ)^W.card ≤ n * (multiplier K:ℝ)^K * (selected W o₀ v 𝒜).card := by
    exact_mod_cast landscape ho hw hn hs hc
  unfold shapeMass
  rw [mul_comm (p^_ : ℝ),←mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (pow_nonneg hp.le _)

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
