import HitTrack

/-!
# A first-moment estimate for all mismatches at once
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

namespace Hit

open OrderLaw
variable {R Q : Finset (Host n)}

theorem mismatch_pointwise (hb : B ⊆ pairs n) (ha : A ⊆ pairs n) (hr : Run (pairs n) R)
    (Δ : ℕ) :
    mark (mismatch Δ B A R) + isolatedCount Δ (B ∪ A) ≤
      OrderLaw.charge (pairs n) (bill Δ) B A R + isolatedCount Δ B := by
  have hh : 0 ≤ OrderLaw.charge (pairs n) (bill Δ) B A R :=
    sum_nonneg fun _ _ => mul_nonneg (mark_nonneg _) (mark_nonneg _)
  have hl := hit_more (subset_union_left (s₁:=B) (s₂:=A)) Δ
  have h₀ : (isolatedCount Δ (B ∪ A):ℝ) ≤ isolatedCount Δ B :=
    Nat.cast_le.mpr (card_le_card hl)
  by_cases h : mismatch Δ B A R
  · rw [mark_true h]
    obtain ⟨G,hg,v,hv,hx⟩ := h
    by_cases hy : v ∈ unhit Δ (B ∪ A)
    · exact add_le_add (charged hb ha hr hg hv hx hy) h₀
    have ht := card_lt_card ((ssubset_iff_of_subset hl).mpr
      ⟨v,hit_more subset_union_left Δ hv,hy⟩)
    refine le_trans ?_ (le_add_of_nonneg_left hh)
    rw [add_comm]
    exact_mod_cast Nat.succ_le_of_lt ht
  rw [mark_false h]; exact add_le_add hh h₀

def mismatches (n Δ : ℕ) (p q : ℝ) :=
  mixed (pairs n) p q fun B A R => mark (mismatch Δ B A R)

theorem track_bound (hp : 0 ≤ p) (hu : p ≤ 1) (hq : 0 ≤ q) (hv : q ≤ 1)
    (ha : 0 ≤ a) (ht : q ≤ a*p) (n Δ : ℕ) :
    mismatches n Δ p q + avgZ n Δ (p+q-p*q) ≤
      a * (((Δ+1).choose 2:ℝ) * avgZ n Δ (p+q-p*q)) + avgZ n Δ p := by
  have h := mixed_order (W:=pairs n) hp hu hq hv
    (c:=fun B A R => mark (mismatch Δ B A R) + isolatedCount Δ (B ∪ A))
    (h':=fun B A R => OrderLaw.charge (pairs n) (bill Δ) B A R + isolatedCount Δ B)
    (fun _ hb _ ha _ hr => mismatch_pointwise hb ha hr Δ)
  rw [mixed_add,mixed_add,mixed_cut _ _ _ (fun X => (isolatedCount Δ X:ℝ)),mixed_base] at h
  have hs := charge_bound hp hu hq hv ha ht (pairs n) (bill Δ)
    (fun G => ((Δ+1).choose 2:ℝ) * isolatedCount Δ G)
    (fun _ hf _ hr => bill_card hf hr Δ)
  rw [coin_factor] at hs
  exact h.trans (add_le_add_left hs _)

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
