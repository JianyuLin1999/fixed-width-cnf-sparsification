import OrderMixed

/-!
# A reserve retains its relative density even after inspecting the whole union
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

open Sprinkle
namespace OrderLaw
variable {V U : Type*} [DecidableEq V] [DecidableEq U]
variable {W A B E F S T : Finset V} {P Q : Finset (Finset V)}
variable {v y : V} {f : Finset (Finset V) → ℝ}

theorem reserve_point (hv : v ∈ W) (p q : ℝ) (g : Finset V → ℝ) :
    (coin W p fun B => coin W q fun F => mark (v ∈ F) * g (B ∪ F)) =
      q * coin W (p+q-p*q) (fun X => g ({v} ∪ X)) := by
  have he (B : Finset V) :
      (coin W q fun F => mark (v ∈ F) * g (B ∪ F)) =
        q * coin W q (fun F => g ({v} ∪ (B ∪ F))) := by
    simpa only [singleton_subset_iff,card_singleton,pow_one,union_left_comm B {v}] using
      coin_force (singleton_subset_iff.mpr hv) q (fun F => g (B ∪ F))
  simp_rw [he]
  rw [coin_factor,coin_union W p q (fun X => g ({v} ∪ X))]

theorem combine (hp : 0 ≤ p) (hu : p ≤ 1) (hq : 0 ≤ q) (hv : q ≤ 1) :
    0 ≤ p+q-p*q ∧ p ≤ p+q-p*q ∧ p+q-p*q ≤ p+q ∧ p+q-p*q ≤ 1 := by
  have hl : p ≤ p+q-p*q := by nlinarith
  exact ⟨hp.trans hl,hl,sub_le_self _ (mul_nonneg hp hq),by nlinarith⟩

theorem reserve_density (hp : 0 ≤ p) (hu : p ≤ 1) (hq : 0 ≤ q) (hv : q ≤ 1)
    (ha : 0 ≤ a) (ht : q ≤ a * p) (hx : v ∈ W)
    (g : Finset V → ℝ) (hg : ∀ X, 0 ≤ g X) :
    (coin W p fun B => coin W q fun F => mark (v ∈ F) * g (B ∪ F)) ≤
      a * coin W (p+q-p*q) g := by
  let u := p+q-p*q
  obtain ⟨hl,hp',_,hu'⟩ := combine hp hu hq hv
  have hj : q ≤ a * u := ht.trans (mul_le_mul_of_nonneg_left hp' ha)
  have hf : 0 ≤ coin W u (fun X => g ({v} ∪ X)) := by
    rw [←coin_fixed W u 0]
    exact coin_mono hl hu' fun _ _ => hg _
  rw [reserve_point hx]
  refine le_trans (mul_le_mul_of_nonneg_right hj hf) ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ha
  have he := coin_force (singleton_subset_iff.mpr hx) u g
  rw [card_singleton,pow_one] at he
  rw [←he]
  exact coin_mono hl hu' fun X _ => mul_le_of_le_one_left (hg X) (mark_upper _)

end OrderLaw

end
end Flagship.Containers.Routing.Universality.Pivot
