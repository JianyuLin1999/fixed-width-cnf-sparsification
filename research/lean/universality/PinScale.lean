import PinBoost
import AnchorScale
import HitReserve

/-!
# Choice of exponent gaps and the bound on the template size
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

def gap (d : ℕ) := margin d / 4
def seed (d : ℕ) := min (gap d) (breakPoint d)
def tiny (d : ℕ) := min (breakPoint d / (2*(d.choose 2:ℝ))) (gap d) / 2
def allocation (d : ℕ) := 2*(d.choose 2:ℝ) * tiny d

theorem gap_pos (hd : 3 ≤ d) : 0 < gap d := by
  have := margin_pos hd
  unfold gap;positivity

theorem seed_pos (hd : 3 ≤ d) : 0 < seed d :=
  lt_min (gap_pos hd) (breakPoint_range hd).1

theorem gap_eq (d : ℕ) : 1/rho d = exponent d + 16*gap d := by
  rw [margin_eq]
  unfold gap
  ring

theorem tiny_pos (hd : 3 ≤ d) :
    0 < tiny d ∧ tiny d < breakPoint d / (2*(d.choose 2:ℝ)) ∧ tiny d < gap d := by
  have hb : 0 < d.choose 2 := Nat.choose_pos (by omega)
  have hx := (breakPoint_range hd).1
  have hy := gap_pos hd
  have hh : 0 < breakPoint d / (2*(d.choose 2:ℝ)) := by positivity
  unfold tiny
  exact ⟨by positivity,by linarith [min_le_left (breakPoint d / (2*(d.choose 2:ℝ))) (gap d)],
    by linarith [min_le_right (breakPoint d / (2*(d.choose 2:ℝ))) (gap d)]⟩

theorem allocation_pos (hd : 3 ≤ d) : 0 < allocation d := by
  have hb : 0 < d.choose 2 := Nat.choose_pos (by omega)
  have := (tiny_pos hd).1
  unfold allocation;positivity

theorem root_size (hd : 3 ≤ d) (Δ L : ℕ) :
    ∃ K, roomFor K Δ L (exponent d+4*gap d) (rho d) := by
  have hr : 0 < rho d := by linarith [rho_ge hd]
  have hx : 0 < exponent d := by unfold exponent;positivity
  have he := gap_pos hd
  have hh : (exponent d+4*gap d)*rho d < 1 := (lt_div_iff₀ hr).mp (by linarith [gap_eq d])
  obtain ⟨K,hK⟩ := exists_nat_gt ((1+rho d)*(2*(Δ:ℝ)+1)^(L+L+1) /
    (1-(exponent d+4*gap d)*rho d))
  exact ⟨K,by positivity,hh,by rw [mul_comm _ (K:ℝ)];exact (div_lt_iff₀ (sub_pos.mpr hh) |>.mp hK).le⟩

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
