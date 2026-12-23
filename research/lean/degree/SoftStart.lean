import SoftSpawn
import SoftSlow

/-!
# Choosing the initial size for all steps at once
-/
namespace Flagship.Containers.Routing.Soft.Families
open Finset Function Fragments Shadow Pivotal Traces
open scoped Classical
noncomputable section
variable {V U : Type} [DecidableEq V] [DecidableEq U] {H A C G : Graph V}
variable {W X Y Z E F S T P R D : Finset V} {v : V}
variable {a b t x q u c y w δ : ℝ} {k n m d r l h i j s z : ℕ}

def initial (h n : ℕ) := (4*(tower h)^2)^(n+1)

theorem initial_upper (hh : 3 ≤ h) (hn : n+1 ≤ tower h) :
    gauge (initial h n) 9 ≤ tower (h+7) := by
  have h₁ : (tower h)^2 ≤ tower (h+1) := by
    rw [level]
    exact square_le (after (by omega))
  have h₂ := product_level (by omega : 2 ≤ h+1) (after (by omega)) h₁
  have h₃ : n+1 ≤ tower (h+2) := hn.trans (rising.monotone (by omega))
  exact base_space (by omega : 4 ≤ h+4) (power_level (by omega : 2 ≤ h+2) h₂ h₃)

theorem initial_lower (hq : 0 < q) (hh : 3 ≤ h) (hn : n+1 ≤ tower h)
    (hw : 1/q ≤ tower h) :
    tower h ≤ initial h n ∧ cap (n+1)*(3/q^2)^n ≤ initial h n := by
  have ht := sixteen hh
  have hl : 2*tower h ≤ 4*(tower h)^2 := by nlinarith
  have hx : 3/q^2 ≤ 4*(tower h:ℝ)^2 := by
    rw [show (3:ℝ)/q^2 = 3*(1/q)^2 by rw [div_pow,one_pow];ring]
    gcongr
    norm_num
  constructor
  · exact le_trans (by omega : tower h ≤ 4*(tower h)^2)
      (le_self_pow₀ (by omega) (by omega))
  unfold initial
  rw [pow_succ' (4*tower h^2) n,Nat.cast_mul]
  have hb : cap (n+1) ≤ (↑(4*tower h^2:ℕ):ℝ) :=
    (cap_bounds (n+1)).2.trans (by exact_mod_cast (Nat.mul_le_mul_left 2 hn).trans hl)
  refine mul_le_mul hb ?_ (by positivity) (by positivity)
  rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact pow_le_pow_left₀ (by positivity) hx n

theorem controlled (hq : 0 < q) (hu : q ≤ 1) (hd : 1/q ≤ tower d) (n : ℕ) :
    ∃ (V : Type) (_d : DecidableEq V) (_f : Fintype V) (H : Graph V),
      Witness H q (cap (n+1)) (n+1) ∧
      Fintype.card V ≤ tower (n+height (n+1)+d+10) := by
  let h := d+height (n+1)+3
  have hh : 3 ≤ h := by unfold h;omega
  have hn : n+1 ≤ tower h :=
    (tower_height _).trans (rising.monotone (by unfold h;omega))
  have hw : 1/q ≤ tower h := hd.trans (Nat.cast_le.mpr (rising.monotone (by unfold h;omega)))
  obtain ⟨h₁,h₂⟩ := initial_lower hq hh hn hw
  obtain ⟨V,dV,fV,H,hh,hs⟩ := rare_system hq hu (cap_nn _)
    (hw.trans (Nat.cast_le.mpr h₁)) (hn.trans h₁) h₂ (initial_upper hh hn)
  refine ⟨V,dV,fV,H,hh,?_⟩
  rw [show n+height (n+1)+d+10 = h+7+n by unfold h;omega]
  unfold gauge at hs
  exact le_trans (by nlinarith) hs

end
end Flagship.Containers.Routing.Soft.Families
