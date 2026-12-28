import TraceSlack

/-!
# Counting whole classes with disjoint purchases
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

/-- Other unpaid classes whose additional purchases miss those of P. -/
def partners (H : Graph V) (W : Finset V) (w : V → ℝ) (f : I → Finset V)
    (J : Finset I) (i : I) (P : Finset I) :=
  (unpaid H W w f J i).filter fun Q => Disjoint (purchase W f i P) (purchase W f i Q)

theorem Failure.partner_sum (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J)
    (hp : P ∈ unpaid H W w f J i) (hj : j ∈ P) :
    (∑ Q ∈ partners H W w f J i P, Q.card) + 1 = (opposite f J i j).card := by
  let g := fun k => if Disjoint (f j \ f i) (f k \ f i) then (1:ℕ) else 0
  have hh := add_sum_erase (traceParts W f J i) (fun Q => ∑ k ∈ Q, g k)
    (trace_own hw a.fam.inj ho hi)
  rw [traceParts_sum_fiberwise, sum_singleton, ← a.unpaid_exact hw hr hc ho hi] at hh
  have hg : g i = 1 := by simp [g]
  rw [hg] at hh
  rw [opposite,card_filter,← hh,add_comm,partners,sum_filter]
  congr 1
  refine sum_congr rfl fun Q hq => ?_
  let d := Disjoint (purchase W f i P) (purchase W f i Q)
  have he : (∑ k ∈ Q, g k) = ∑ _k ∈ Q, if d then 1 else 0 := by
    refine sum_congr rfl fun k hk => ?_
    simp only [g,d,purchase_eq ho hi (mem_filter.mp hp).1 hj,
      purchase_eq ho hi (mem_filter.mp hq).1 hk]
  rw [he]
  by_cases hd : d <;> simp [hd, show Disjoint (purchase W f i P) (purchase W f i Q) = d from rfl]

theorem Failure.partner_limit (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i))
    (hl : ∀ k : ℕ, k < m → ∀ Q ⊆ J, left W w f T Q < (k:ℝ)+1 → Q.card ≤ 2^k)
    (hi : i ∈ J)
    (hp : P ∈ unpaid H W w f J i) :
    (∑ Q ∈ partners H W w f J i P, Q.card) ≤ 2^(m-3) - 1 := by
  have ht := traceParts_info (mem_filter.mp hp).1
  obtain ⟨j,hj⟩ := ht.1
  have hh := a.opposite_limit hw hr hc ho hl hi (ht.2.1 hj) (unpaid_out hp hj)
  rw [← a.partner_sum hw hr hc ho hi hp hj] at hh
  omega

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
