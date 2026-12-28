import TraceOpposite
import TraceSixteen

/-!
# Intersecting purchases and the residual price of disjoint classes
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

/-- The purchases outside the reference cover, constant on a trace class. -/
def purchase (W : Finset V) (f : I → Finset V) (i : I) (P : Finset I) :=
  core W f P \ f i

theorem purchase_eq (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J)
    (hp : P ∈ traceParts W f J i) (hj : j ∈ P) : purchase W f i P = f j \ f i := by
  refine Subset.antisymm (sdiff_subset_sdiff (core_in hj) Subset.rfl) ?_
  intro x hx
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨mem_core.mpr ⟨(ho j).1 hx,fun k hk => ?_⟩,hn⟩
  by_contra h
  have hh : x ∈ (living W f J \ f i) \ f k := mem_sdiff.mpr ⟨mem_sdiff.mpr
    ⟨trace_lives ho ((traceParts_info hp).2.1 hj) hi hx hn,hn⟩,h⟩
  rw [(traceParts_info hp).2.2 k hk j hj] at hh
  exact (mem_sdiff.mp hh).2 hx

theorem unpaid_out (hp : P ∈ unpaid H W w f J i) (hj : j ∈ P) : i ≠ j := by
  rintro rfl
  exact (mem_filter.mp hp).2 ⟨_,hj,fun _ hv h => ((mem_sdiff.mp hv).2 h).elim⟩

theorem trace_nested_price (a : Family W w f T) (hs : Q ⊆ P)
    (hi : i ∈ P) :
    left W w f T Q + mass w (purchase W f i Q) ≤ left W w f T P := by
  have hh : mass w (purchase W f i Q) ≤ extra W w f P Q :=
    a.mono (sdiff_subset_sdiff Subset.rfl (core_in hi))
  unfold left
  linarith only [hh,extra_add (W:=W) (w:=w) (f:=f) hs]

theorem opposite_sub (ho : ∀ i, Pure H W w T (f i))
    (hi : i ∈ J) (hp : P ∈ traceParts W f J i) (hj : j ∈ P)
    (hq : Q ∈ traceParts W f J i) (hd : Disjoint (purchase W f i P) (purchase W f i Q)) :
    Q ⊆ opposite f J i j := by
  intro k hk
  rw [purchase_eq ho hi hp hj,purchase_eq ho hi hq hk] at hd
  exact mem_filter.mpr ⟨(traceParts_info hq).2.1 hk,hd⟩

theorem Failure.disjoint_price (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J) (hp : P ∈ unpaid H W w f J i)
    (hq : Q ∈ unpaid H W w f J i) (hd : Disjoint (purchase W f i P) (purchase W f i Q)) :
    left W w f T Q + 4 ≤ left W w f T J := by
  have hp' := (mem_filter.mp hp).1
  have hq' := (mem_filter.mp hq).1
  obtain ⟨j,hj⟩ := (traceParts_info hp').1
  obtain ⟨k,hk⟩ := (traceParts_info hq').1
  have h₁ := a.opposite_drop hw hr hc ho hi ((traceParts_info hp').2.1 hj) (unpaid_out hp hj)
  have h₂ := trace_nested_price a.fam (opposite_sub ho hi hp' hj hq' hd)
    (opposite_own f hi j)
  rw [purchase_eq ho hi hq' hk] at h₂
  have h₃ := trace_one_side hw hr hc ho hi ((traceParts_info hq').2.1 hk) (unpaid_out hq hk)
    a.fam.inj
  linarith only [h₁,h₂,h₃]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
