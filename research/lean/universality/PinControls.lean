import PinPortion

/-!
# Parameters for completing an embedded patch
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

def discount (K : ℕ) (u : ℝ) := (u/8)/((K:ℝ)+1)

theorem discount_ok (hu : 0 ≤ u) (hh : u/2 ≤ 1) (K : ℕ) :
    discount K u ≤ 1 ∧ 0 ≤ discount K u ∧ discount K u * ((K:ℝ)+1) = u/8 := by
  unfold discount
  have := Nat.cast_nonneg (α:=ℝ) K
  exact ⟨(div_le_iff₀ (by positivity)).mpr (by linarith),by positivity,div_mul_cancel₀ _ (by positivity)⟩

theorem discount_mul (hu : 0 ≤ u) (hh : u/2 ≤ 1) (h : m ≤ (K+1)*r) (w : ℕ) :
    (w:ℝ) * discount K u * m ≤ w * (u*r) / 8 := by
  obtain ⟨_,hp,hq⟩ := discount_ok hu hh K
  have ht : (m:ℝ) ≤ ((K:ℝ)+1)*r := by exact_mod_cast h
  refine (mul_le_mul_of_nonneg_left ht (mul_nonneg (Nat.cast_nonneg w) hp)).trans_eq ?_
  rw [←mul_assoc, mul_assoc (w:ℝ),hq]
  ring

structure Controls (n K d Δ D b : ℕ) (ρ α η : ℝ) : Prop where
  size : 0 < d
  spacing : 2 ≤ b
  radiusBound : 96*breadth Δ D ≤ b
  buffer : 1536*((K:ℝ)+1)*radius Δ D ≤ b
  depth : 0 < D
  spare : 2 ≤ (D:ℝ)*η
  density : 0 < ρ
  gap : 1/ρ = α+16*η
  half : rate n (η/2) ≤ 1/4
  saving : overhead Δ * rate n (7*η) ≤ discount K (Pivot.budget b d)
  tight : overhead (magnify K Δ) * rate n (η/2) ≤ discount K (1/64)

theorem Controls.pos (hp : Controls n K d Δ D b ρ α η) : 0 < η := by
  by_contra! he
  have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg D) he
  linarith [hp.spare]

theorem Controls.space (hp : Controls n K d Δ D b ρ α η) : 0 < b := by
  have := hp.spacing
  omega

theorem lift_size (hz : Z.card ≤ K) (hr : 0 < r) (hm : Z.card + r = m) :
    m ≤ (K+1)*r := by
  rw [add_mul,one_mul]
  have := Nat.le_mul_of_pos_right K hr
  omega

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
