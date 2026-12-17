import PinMoments

/-!
# The price parameters are fixed before the host order tends to infinity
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

theorem saving_limit (ha : 0 < a) (hu : 0 < u) (x : ℝ) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, x * rate n a ≤ discount K u := by
  have h := (rate_vanish ha).const_mul x
  rw [mul_zero] at h
  exact h.eventually_le_const (by unfold discount;positivity)

theorem controls_event (hd : 3 ≤ d) (Δ K : ℕ) :
    ∃ D b, ∀ᶠ n : ℕ in atTop, Controls n K d Δ D b (rho d) (exponent d) (gap d) := by
  have he := gap_pos hd
  obtain ⟨D,hD⟩ := exists_nat_gt (2 / gap d)
  have hD' : 0 < D := Nat.cast_pos.mp ((by positivity : 0 < 2/gap d).trans hD)
  obtain ⟨b,hb⟩ := exists_nat_gt (max 2 (max (96*breadth Δ D)
    (1536*((K:ℝ)+1)*radius Δ D)))
  obtain ⟨hb₁,hb₂⟩ := max_lt_iff.mp hb
  obtain ⟨hb₃,hb₄⟩ := max_lt_iff.mp hb₂
  have hb' : 2 < b := by exact_mod_cast hb₁
  have h₀ := budget_pos (show 0 < b by omega) (show 0 < d by omega)
  refine ⟨D,b,?_⟩
  filter_upwards [(rate_vanish (half_pos he)).eventually_le_const (by norm_num : (0:ℝ) < 1/4),
    saving_limit (by positivity : 0 < 7*gap d) h₀ (overhead Δ) K,
    saving_limit (half_pos he) (by norm_num : (0:ℝ) < 1/64) (overhead (magnify K Δ)) K]
    with n h₁ h₂ h₃
  exact ⟨by omega,hb'.le,hb₃.le,hb₄.le,hD',((div_lt_iff₀ he).mp hD).le,
    lt_of_lt_of_le (by norm_num) (rho_ge hd),gap_eq d,h₁,h₂,h₃⟩

theorem at_one_more (hm : 0 < m) (ha : 0 < a) :
    chunk (m+1) a ≤ chunk m a + 1 := by
  have hr : rate (m+1) a ≤ rate m a :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast Nat.le_succ m) (neg_nonpos.mpr ha.le)
  have hx := rate_le_one hm ha.le
  unfold chunk
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  linarith [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) m)]

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
