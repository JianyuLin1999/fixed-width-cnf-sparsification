import CoreInsertion

/-!
# Uniform admission, and a local bound independent of the total loss
-/
namespace Flagship.Containers.Routing.Regular
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R d₀ : ℝ} {m k n r i h s l j d : ℕ} {v : V}
variable {α β γ c₀ θ B₀ : ℝ}
open RatioBound

theorem Optimal.admit_quarter (hk : Optimal K W p) (hp : 0 < p) (hp' : p ≤ 1)
    (hx : X ⊆ W) (hl : Legal K X) :
    (1/4:ℝ)^X.card * Real.exp ((p/4)*(newBlocks K W X).card) ≤ admission K W (p/4) X := by
  refine le_of_mul_le_mul_right ?_ (admit_min (by positivity : 0 ≤ p/4) hl W)
  rw [mul_right_comm,←sq]
  exact (mul_le_mul_of_nonneg_right (hk.admit_lower hp hp' hx)
    (Real.exp_pos _).le).trans (hk.admit_upper hp.le X)

theorem Optimal.admit_full (hk : Optimal K W p) (hp : 0 < p) (hp' : p ≤ 1)
    (hx : X ⊆ W) (hl : Legal K X) :
    (1/16:ℝ)^X.card * Real.exp ((p/4)*(newBlocks K W X).card) ≤ admission K W p X := by
  rw [show (1/16:ℝ)=1/4*(1/4) by norm_num,mul_pow,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hk.admit_quarter hp hp' hx hl)
    (by positivity)).trans (hk.admit_lower hp hp' hx)

theorem Optimal.local_bound (hk : Optimal K W p) (hp : 0 < p) (hp' : p ≤ 1)
    (hx : X ⊆ W) (hl : Legal K X) :
    p * (newBlocks K W X).card ≤ 4 * X.card * Real.log 4 := by
  have hh := (hk.admit_quarter hp hp' hx hl).trans
    (admit_max (by positivity) hk.legal W X)
  rw [one_div,inv_pow,inv_mul_le_iff₀ (by positivity),mul_one,
    ←Real.exp_log (by positivity : (0:ℝ)<4^X.card),Real.log_pow,Real.exp_le_exp] at hh
  linarith

theorem core (hp : 0 < p) (hp' : p ≤ 1) (hh : Legal H ∅) (W : Finset V) :
    ∃ K, Refines W K H ∧ Legal K ∅ ∧ D K W p ∅ ≤ 4 * D H W p ∅ ∧
      (∀ A, Refines W A K → stay K A W p ≤ stay K A W (p/4)^2) ∧
      ∀ X ⊆ W, Legal K X →
        p * (newBlocks K W X).card ≤ 4 * X.card * Real.log 4 ∧
        (1/16:ℝ)^X.card ≤ admission K W p X := by
  obtain ⟨K,hr,hk,hd⟩ := select hp hh W
  refine ⟨K,hr,hk.legal,hd,?_,?_⟩
  · intro A ha
    exact (le_mul_of_one_le_right (stay_min hp.le _ _ _)
      (Real.one_le_exp_iff.mpr (by positivity))).trans (hk.gain hp.le ha)
  · intro X hx hl
    refine ⟨hk.local_bound hp hp' hx hl,?_⟩
    exact (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp_iff.mpr (by positivity))).trans (hk.admit_full hp hp' hx hl)

end
end Flagship.Containers.Routing.Regular
