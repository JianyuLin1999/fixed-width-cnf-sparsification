import ReachRemoval
import ReachCrowding

/-!
# Charging all suppressed levels to one entropy
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

namespace Sprinkle
variable {f g₀ : Finset V → ℝ} {L K M : ℕ}

open Universality.Pivot
namespace Reach



omit [DecidableEq V] in
theorem bySize (ha : ∀ F ∈ A, F.Nonempty ∧ F.card ≤ s) (f : Finset V → ℝ) :
    (∑ F ∈ A, f F) = ∑ i ∈ range s, ∑ F ∈ A with F.card = i+1, f F := by
  have h : ∀ F ∈ A, F.card-1 ∈ range s := by
    intro F hf
    have h₁ := (ha F hf).1.card_pos
    have h₂ := (ha F hf).2
    exact mem_range.mpr (by omega)
  rw [←sum_fiberwise_of_maps_to (g:=fun F => F.card-1) h f]
  refine sum_congr rfl fun i _ => sum_congr (filter_congr fun F hf => ?_) fun _ _ => rfl
  have h₁ := (ha F hf).1.card_pos
  omega

theorem rare_near (hn : Near H L) (W X : Finset V) (t c : ℝ) (s : ℕ) :
    Near (rare H W X t c s) L :=
  hn.down fun _ hf => (mem_filter.mp hf).2.2.2.1

theorem level (ht : 0 ≤ t) (hx : Legal H X) (hh : 1 ≤ h)
    (hn : Near A L) (hs : L * chance t ≤ h)
    (hk : 1 ≤ k) (hc : 0 ≤ c) (hc' : c ≤ 1/8)
    (ha : ∀ F ∈ A, F ⊆ W ∧ F.card = k ∧ Z H W t (X ∪ F) ≤ c^k * Z H W t X) :
    loadSum A H W t X ≤ 16 * (16*h*c)^k * D H W t X * Z H W t X := by
  have h1 : c^k ≤ 1/8 :=
    (pow_le_of_le_one hc (show c ≤ 1 by linarith) (by omega : k ≠ 0)).trans hc'
  have hz := Z_nonneg ht H W X
  have hv := near_pack ht hx hh hn
    (hs.trans (le_mul_of_one_le_left (by linarith) (show (1:ℝ) ≤ k by exact_mod_cast hk)))
    (fun F hf => ⟨(ha F hf).1,(ha F hf).2.1⟩)
    (fun F hf => (ha F hf).2.2.trans (mul_le_mul_of_nonneg_right h1 hz))
  refine (level_load ht (fun F hf => (ha F hf).2.1) (fun F hf => (ha F hf).2.2)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ hz
  refine (mul_le_mul_of_nonneg_right hv (pow_nonneg hc _)).trans_eq ?_
  rw [mul_pow (16*h)]
  ring

theorem geom (hx : 0 ≤ x) (hx' : x ≤ 1/2) (s : ℕ) :
    (∑ i ∈ range s, x^(i+1)) ≤ 2*x := by
  induction s with
  | zero => simp;positivity
  | succ s ih =>
    rw [sum_range_succ']
    simp_rw [pow_succ' x (_+1)]
    rw [←mul_sum,pow_one]
    linarith [mul_le_mul_of_nonneg_left ih hx,mul_le_mul_of_nonneg_left hx' hx]


end Reach
end Sprinkle

end
end Flagship.Containers.Routing
