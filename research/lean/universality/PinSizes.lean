import PinMove
import PivotSizes

/-!
# Two admissible deletion sizes for every bounded template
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

def source (G : Host n) (d : ℕ) (v : Fin n) (k : ℕ) :=
  ∀ s, 0 < s → s ≤ k+1 → (∃ t : ℕ, s+t*d=n) → supplied G d v s

theorem usable (ha : source G d v k) (hd : 0 < d) (hb : 2 ≤ b)
    (hm : m+t*d=n) (hm' : m ≤ k+1) (ht : 16*K*m ≤ n)
    (hj : 0 < j) (hk : j ≤ K) (hr : j+r=m) :
    ∃ s ∈ range n, fits d b r s ∧
      (above j {v}).card ≤ 8 * (pool G d v j s ((n-j)%d)).card := by
  have hh : r+t*d = n-j := by omega
  have hh' : (r:ℝ) ≤ 1*((n-j:ℕ):ℝ) := by rw [one_mul];exact_mod_cast (by omega : r ≤ n-j)
  obtain ⟨s,hs,hf⟩ := grid_pick hd hb hh hh'
  obtain ⟨_,_,u,hu⟩ := grid_residue hs
  have h₀ : (n-j)%d ≤ r := by
    rw [←hh,Nat.add_mul_mod_self_right]
    exact Nat.mod_le ..
  have hv := Nat.mod_add_div' (n-j) d
  have hx := hf.1
  have hy (x : ℕ) (h : x ≤ r) : 16*j*x ≤ n :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hk) (show x ≤ m by omega)).trans ht
  exact ⟨s,mem_range.mpr (by omega),hf,joint hj (by omega) (hy s hx) (hy _ h₀)
    (ha _ (by omega) (by omega) ⟨u,by omega⟩)
    (ha _ (by omega) (by omega) ⟨(n-j)/d,by omega⟩)⟩

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
