import KeepPetals

/-!
# The exact persistence loss on uniform linear hypergraphs
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

open Transversal

def balanced (H : Graph V) (p q : V → ℝ) (u : V) :=
  ∀ E ∈ H, u ∈ E → (∑ v ∈ E.erase u, q v) = 1 - rests p (E.erase u)

theorem miss_exact (hl : linear H) (hu : u ∈ core H Z) (ht : balanced H p q u) :
    miss H p Z = termWeight (residual H Z) (spare H Z) q := by
  rw [miss_eq]
  refine tight (separate hl ⟨u,hu⟩) (fun F hf => petal_inside hf) ?_
  intro F hf
  obtain ⟨E,he,rfl⟩ := mem_image.mp hf
  obtain ⟨he,hs⟩ := mem_filter.mp he
  by_cases hn : (E \ core H Z).Nonempty
  · obtain ⟨v,hv⟩ := hn
    have hh : E \ core H Z = E.erase u := by
      rw [one_core hl hu he hs hv]
      ext
      simp [and_comm]
    rw [hh]
    exact ht E he (core_inside he hs hu)
  simp [not_nonempty_iff_eq_empty.mp hn,rests]

theorem linear_exact (hb : Based H W) (hl : linear H) (ht : ∀ u, balanced H p q u)
    (z w : V → ℝ) : gap H W z p w =
      fanSum H W z (fun v => z v * q v) (fun v => w v * p v) := by
  rw [loss hb,fan_eq]
  refine sum_congr rfl fun Z _ => ?_
  by_cases hc : (core H Z).Nonempty
  · obtain ⟨u,hu⟩ := hc
    simp only [miss_exact hl hu (ht u)]
  simp [charge,not_nonempty_iff_eq_empty.mp hc]

theorem linear_uniform (hb : Based H W) (hl : linear H)
    (hr : ∀ E ∈ H, E.card = k + 1) (z w : V → ℝ) (d : ℝ) :
    gap H W z (fun _ => d) w =
      fanSum H W z (fun v => z v * activity d k) (fun v => w v * d) := by
  refine linear_exact hb hl (fun u E he hu => ?_) z w
  simp only [sum_const,rests,prod_const,card_erase_of_mem hu,hr E he,
    Nat.add_sub_cancel,nsmul_eq_mul,activity]
  rcases Nat.eq_zero_or_pos k with hk|hk
  · simp [hk]
  field_simp

end
end Flagship.Containers.Routing.Persistence
