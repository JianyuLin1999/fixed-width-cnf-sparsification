import PinReserve

/-!
# Uniform conditional success on the complement plus one fixed point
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

def funds (n Δ : ℕ) := Hit.budgetRate n Δ (allocation (Δ+1))
def sizeAt (m Δ : ℕ) := oneSize m (Δ+1) (breakPoint (Δ+1))

theorem funds_ok (hΔ : 2 ≤ Δ) :
    ∀ᶠ n in atTop, 0 ≤ funds n Δ ∧ funds n Δ ≤ 1 := by
  have hd : 3 ≤ Δ+1 := by omega
  filter_upwards [Hit.reserve_space hΔ (allocation_pos hd) (by norm_num : (0:ℝ)<1),
    window_bounds hΔ 0,window_bounds hΔ 1,eventually_gt_atTop (0:ℕ)] with n h hx hy hn
  refine ⟨?_,(le_add_of_nonneg_left hx.1).trans (h.trans hy.2.2.1)⟩
  rw [funds,Hit.budget_eq hn]
  unfold Hit.spare rate
  positivity

theorem boosted (hΔ : 2 ≤ Δ) (hs : 0 < s) :
    ∀ᶠ n in atTop, ¬(Δ+1) ∣ (n-s+1) →
      Boost (n-s+1) (n-s) Δ (sizeAt (n-s) Δ) (funds n Δ) := by
  let d := Δ+1
  have hd : 3 ≤ d := by unfold d;omega
  have h₀ : 0 < d := by omega
  have hy := seed_pos hd
  obtain ⟨L,hL⟩ := exists_nat_gt (1/seed d)
  have hL' : 1 ≤ seed d * L := by rw [mul_comm]; exact ((div_lt_iff₀ hy).mp hL).le
  obtain ⟨K,hK⟩ := root_size hd Δ L
  obtain ⟨D,b,hb⟩ := scheme_event hΔ hK
  obtain ⟨hx,hx'⟩ := breakPoint_range hd
  have h' := tendsto_sub_atTop_nat s
  have h'' := (tendsto_add_atTop_nat 1).comp h'
  filter_upwards [h''.eventually hb,h''.eventually (root_event hy hL' K),
    h''.eventually (eventually_ge_atTop (2*K)),h'.eventually (chunk_bounds h₀ hx'),
    h'.eventually (chunk_residue hx h₀ hx'),h'.eventually (sprinkle_bounds hΔ hx),
    h'.eventually (plenty hΔ hx hx'),reserve hΔ,funds_ok hΔ,eventually_gt_atTop (2*s)]
    with n hp hr hn hh ht hw hP hq hu hn'
  intro h
  simp only [comp_apply] at hp hr hn
  obtain ⟨t,ht⟩ := ht.2
  have hc := (at_one_more (by omega : 0 < n-s) hx).trans (add_le_add_left hh.1 1)
  exact raise_boost (hp _ hc) rfl h hn hr ht hw.1 hw.2.1 hP (hq _ (by omega) (by omega)) hu.2

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
