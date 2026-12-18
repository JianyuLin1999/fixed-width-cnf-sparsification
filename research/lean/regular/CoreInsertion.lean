import CoreComparison

/-!
# A two-sided insertion inequality on every admitted set
-/
namespace Flagship.Containers.Routing.Regular
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R d₀ : ℝ} {m k n r i h s l j d : ℕ} {v : V}
variable {α β γ c₀ θ B₀ : ℝ}
open RatioBound

def admission (K : Graph V) (W : Finset V) (t : ℝ) (X : Finset V) :=
  Sprinkle.Z K W t X / Sprinkle.Z K W t ∅

def newBlocks (K : Graph V) (W X : Finset V) :=
  blocked K W X \ blocked K W ∅

theorem admit_max (hp : 0 ≤ p) (hk : Legal K ∅) (W X : Finset V) :
    admission K W p X ≤ 1 := by
  rw [admission,div_le_one (Z_pos hp hk W)]
  exact Z_anti hp _ _ (empty_subset _)

theorem admit_min (hp : 0 ≤ p) (hx : Legal K X) (W : Finset V) :
    0 < admission K W p X :=
  div_pos (Z_pos hp hx W) (Z_pos hp (hx.mono (empty_subset _)) W)

theorem admit_eq (hp : 0 ≤ p) (hk : Legal K ∅) (hx : X ⊆ W) :
    chance p ^ X.card * admission K W p X = 1 - stay K (insert X K) W p := by
  have hh := Z_pos hp hk W
  rw [admission,stay,←mul_div_assoc,←DualTime.deletion hx,←start,←start,sub_div,div_self hh.ne']

theorem Optimal.admit_lower (hk : Optimal K W p) (hp : 0 < p) (hp' : p ≤ 1)
    (hx : X ⊆ W) :
    (1/4:ℝ)^X.card * admission K W (p/4) X ≤ admission K W p X := by
  have ha : Refines W (insert X K) K :=
    fun _ _ h E he => h E (mem_insert_of_mem he)
  obtain ⟨hc,hc'⟩ := chance_ratio hp (t := p) (by linarith) le_rfl hp'
  have hu : 0 ≤ p/4 := by positivity
  refine le_of_mul_le_mul_left ?_ (pow_pos hc X.card)
  rw [←mul_assoc,←mul_pow,mul_comm (chance p)]
  calc
    _ ≤ chance (p/4) ^ X.card * admission K W (p/4) X :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc' _)
        (div_nonneg (Z_nonneg hu _ _ _) (Z_nonneg hu _ _ _))
    _ ≤ _ := by
      rw [admit_eq hu hk.legal hx,admit_eq hp.le hk.legal hx]
      exact sub_le_sub_left (hk.monotone hp.le ha) _

theorem Optimal.admit_upper (hk : Optimal K W p) (hp : 0 ≤ p) (X : Finset V) :
    admission K W p X * Real.exp ((p/4)*(newBlocks K W X).card) ≤
    admission K W (p/4) X ^ 2 := by
  have hi : Refines W (residual K X W) K :=
    fun Y hy ha => ((residual_legal hy).mp ha).mono subset_union_right
  have he : blocked (residual K X W) W ∅ = blocked K W X := by
    ext v
    simp only [blocked,mem_filter]
    exact and_congr_right fun hv => by
      rw [residual_legal (insert_subset hv (empty_subset W)),union_insert,union_empty]
  have h := hk.gain hp hi
  rw [stay,stay,he,residual_Z,residual_Z] at h
  exact h

end
end Flagship.Containers.Routing.Regular
