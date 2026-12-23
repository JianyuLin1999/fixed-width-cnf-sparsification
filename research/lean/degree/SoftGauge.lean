import SoftTiers
import SoftSquare

/-!
# Bounding the size of an array by one further exponential
-/
namespace Flagship.Containers.Routing.Soft.Families
open Finset Function Fragments Shadow Pivotal Traces
open scoped Classical
noncomputable section
variable {V U : Type} [DecidableEq V] [DecidableEq U] {H A C G : Graph V}
variable {W X Y Z E F S T P R D : Finset V} {v : V}
variable {a b t x q u c y w δ : ℝ} {k n m d r l h i j s z : ℕ}

theorem room_bounds (z k : ℕ) (l : ℕ) (he : l = room z k) :
    16 ≤ l ∧ z+k+8 ≤ l ∧ 2^k ≤ l := by
  let a := z+k+8
  have h : 4 ≤ a := by unfold a;omega
  have h' : a ≤ a^2 := by nlinarith
  have h₁ : 2^a ≤ l := by
    rw [he]
    exact Nat.pow_le_pow_right (by decide) h'
  refine ⟨(show 16 ≤ 2^4 by decide).trans ((Nat.pow_le_pow_right (by decide) h).trans h₁),
    Nat.lt_two_pow_self.le.trans h₁,?_⟩
  exact (Nat.pow_le_pow_right (by decide) (show k ≤ a by unfold a;omega)).trans h₁

theorem card_site (V : Type) [Fintype V] (l : ℕ) :
    Fintype.card (Site V l) =
      2 * 2^Fintype.card V * l + l^2 * Fintype.card V := by
  simp only [Site,Port,Index,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_finset]
  ring

theorem array_bound (he : l = room z k) :
    2 * 2^k * l + l^2 * k ≤ l^4 := by
  obtain ⟨hl,hz,hk⟩ := room_bounds z k l he
  have h₁ : 2 * 2^k * l ≤ l^3 := by
    rw [pow_succ,pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) hk) le_rfl
  have h₂ : l^2*k ≤ l^3 := by
    rw [pow_succ l 2]
    exact Nat.mul_le_mul_left _ (by omega)
  have h₃ := Nat.mul_le_mul_left (l^3) (show 2 ≤ l by omega)
  rw [pow_succ l 3]
  omega

theorem step_space (he : l = room z k) (hk : j ≤ 2 * 2^k * l + l^2 * k) :
    gauge z j ≤ 2^gauge z k := by
  obtain ⟨hl,h₁,_⟩ := room_bounds z k l he
  have h₂ := hk.trans (array_bound he)
  have hp : 0 < l := by omega
  have h₃ : l ≤ l^4 := le_self_pow₀ (by omega) (by decide)
  have h₄ : z+j+8 ≤ l^5 := by
    have h := Nat.mul_le_mul_left (l^4) (show 2 ≤ l by omega)
    rw [pow_succ l 4]
    omega
  have he' : 2^gauge z k = l^16 := by rw [he,room,gauge,mul_comm 16,pow_mul]
  rw [he']
  refine (Nat.mul_le_mul hl (Nat.pow_le_pow_left h₄ 2)).trans ?_
  rw [←pow_mul,←pow_succ']
  exact Nat.pow_le_pow_right hp (by decide)

end
end Flagship.Containers.Routing.Soft.Families
