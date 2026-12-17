import PinConstants
import LiftPlan

/-!
# The embedding scheme exists at all sufficiently large orders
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

theorem inverse_factor (d : ℕ) (hn : 0 < n) :
    rate n (breakPoint d) * factor (seed d) n ≤ 1 := by
  have hh : (n:ℝ) ≥ 1 := by exact_mod_cast hn
  unfold rate factor
  rw [←Real.rpow_add (by positivity)]
  exact Real.rpow_le_one_of_one_le_of_nonpos hh (by
    unfold seed;linarith [min_le_right (gap d) (breakPoint d)])

theorem rate_order (hn : 0 < n) (h : x ≤ y) : rate n y ≤ rate n x :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (neg_le_neg h)

theorem scheme_event (hΔ : 2 ≤ Δ)
    (hk : roomFor K Δ L (exponent (Δ+1)+4*gap (Δ+1)) (rho (Δ+1))) :
    let d := Δ+1
    let x := breakPoint d
    ∃ D b, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, chunk n x ≤ (k:ℝ)+1 →
      Scheme n k K L d Δ D b (rho d) (exponent d) (gap d) (rate n x) (seed d) := by
  intro d x
  have hd : 3 ≤ d := by unfold d;omega
  have hg := gap_pos hd
  have hy : 0 < gap d/6 := by positivity
  have ha : 0 < exponent d := by unfold exponent;positivity
  obtain ⟨hx,hx'⟩ := breakPoint_range hd
  obtain ⟨D,b,hb⟩ := controls_event hd Δ K
  have h₅ := (rate_vanish hx).const_mul (16*(K:ℝ))
  rw [mul_zero] at h₅
  refine ⟨D,b,?_⟩
  filter_upwards [hb,(rate_vanish hx).eventually_le_const (by norm_num : (0:ℝ) < 1/2),
    h₅.eventually_le_const (by norm_num : (0:ℝ) < 1),
    (chunk_grows hx').eventually_ge_atTop (d:ℝ),
    (factor_grows hy).eventually_ge_atTop ((Δ+1:ℕ):ℝ),scale_eventually hy,
    ready_sublinear hΔ (rho_ge hd) (preparation Δ) ha (margin_pos hd) (margin_eq _),
    eventually_gt_atTop (0:ℕ)] with n hc hh ht h₀ h₁ h₂ h₃ hn
  intro k h
  refine ⟨hc,hk,hh,ht,inverse_factor d hn,by rwa [mul_comm],?_,h₁,h₂,rate_le_one hn
    (by positivity),?_⟩
  · have he : (d:ℝ) ≤ k+1 := h₀.trans h
    exact (Nat.mod_lt n hc.size).le.trans (by exact_mod_cast he)
  intro m hm hu
  obtain ⟨p,hp,hu,hr,hl⟩ := h₃ m hm hu
  exact ⟨p,hp,hu,hr,hl.trans (rate_order hn (by unfold gap; linarith [margin_pos hd]))⟩

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
