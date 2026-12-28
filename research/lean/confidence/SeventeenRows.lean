import TraceThird
import SplitWidthOverlap

/-!
# Omission rows on seventeen labels
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {A W U X Y S F E D B Z : Finset V} {v₀ u₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

variable {H G : Graph V}
open Dyad Dyad.Exact Dyad.Exact.Edit

theorem Failure.eight_row (a : Failure W w f T J m) (hn : J.card = 17)
    (hp : RowAt f J P) : P.card ≤ 8 := by
  have h : 2 * P.card < J.card := by exact_mod_cast a.row_half hp
  omega

theorem Failure.four_inter (a : Failure W w f T J m) (hn : J.card = 17)
    (hp : RowAt f J P) (hq : RowAt f J Q) (hne : P ≠ Q) :
    (P ∩ Q).card ≤ 4 := by
  have h : 4 * (P ∩ Q).card < J.card := by exact_mod_cast a.trace_quarter hp hq hne
  omega

/-- Restrict the count of unit charges to an arbitrary set of labels outside a row. -/
theorem Family.row_test (a : Family W w f T) (hp : RowAt f J P)
    (hs : Q ⊆ J) (hd : Disjoint P Q)
    (hk : ∀ R, RowAt f J R → Disjoint P R → (Q ∩ R).card ≤ k) :
    (Q.card:ℝ) ≤ extra W w f J P * k := by
  refine (a.count hp hs hd).trans ?_
  change _ ≤ mass w (pool W f J P) * k
  rw [mass,sum_mul]
  refine sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (a.pos v)
  obtain ⟨hr,he⟩ := hp.neighbor hv
  exact_mod_cast hk _ hr he

theorem Failure.cost_with_eight (a : Failure W w f T J m) (hn : J.card = 17)
    (hp : RowAt f J P) (hq : RowAt f J Q) (hd : Disjoint P Q) (he : Q.card = 8) :
    3/2 ≤ extra W w f J P := by
  have ht : ¬ J ⊆ P ∪ Q := by
    intro hu
    have := (card_le_card hu).trans (card_union_le P Q)
    have := a.eight_row hn hp
    omega
  obtain ⟨i,hi,h⟩ := not_subset.mp ht
  have hip : i ∉ P := fun hh => h (mem_union_left _ hh)
  have hiq : i ∉ Q := fun hh => h (mem_union_right _ hh)
  have hu := a.fam.count hp hq.sub.1 hd
  have hv : 1 ≤ mass w (pool W f J P \ f i) := by
    rw [pool_charge hi]
    exact a.fam.charge hp hi hip
  have hc : (Q.card : ℝ) + 4 * mass w (pool W f J P \ f i) ≤
      8 * extra W w f J P := by
    refine (add_le_add hu (le_refl _)).trans ?_
    have ha : pool W f J P \ f i = (pool W f J P).filter fun v => v ∉ f i := by
      ext; simp
    rw [ha, show extra W w f J P = mass w (pool W f J P) from rfl,
      mass,mass,sum_filter,mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun v hh => ?_
    have hw := a.fam.pos v
    split
    next hx =>
      have hh' : Q ≠ omissions f J v := fun e => hiq (e.symm ▸ mem_omissions.mpr ⟨hi,hx⟩)
      have ht : ((Q ∩ omissions f J v).card:ℝ) ≤ 4 := by
        exact_mod_cast a.four_inter hn hq (hp.neighbor hh).1 hh'
      linarith only [mul_le_mul_of_nonneg_left ht hw]
    next =>
      have ht : ((Q ∩ omissions f J v).card:ℝ) ≤ 8 := by
        exact_mod_cast (card_le_card (show Q ∩ omissions f J v ⊆ Q from inter_subset_left)).trans_eq he
      linarith only [mul_le_mul_of_nonneg_left ht hw]
  rw [he] at hc
  push_cast at hc
  linarith only [hc,hv]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
