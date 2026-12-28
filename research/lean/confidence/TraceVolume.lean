import TraceDistance
import TraceDeletion

/-!
# Unused binary patterns in a focused family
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

theorem Failure.projection_price (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (h : avoidsEdges H (living W f J \ S)) :
    m + 4 ≤ S.card := by
  have hh := a.projected_bound hw hr hc ho h
  have hc' : 8 ≤ S.card := by
    by_contra! ht
    have ht' := (Nat.mul_le_mul_right (S.card+1) (a.seventeen hw hr hc ho)).trans hh
    interval_cases S.card <;> norm_num at ht'
  by_contra! ht
  have hn : J.card * 8 ≤ 2^(m+3) := by
    refine (Nat.mul_le_mul_left _ (by omega : 8 ≤ S.card+1)).trans (hh.trans ?_)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add] at hn
  exact a.size.not_ge (Nat.le_of_mul_le_mul_right hn (by decide))

theorem trace_outside (ho : ∀ i, Pure H W w T (f i)) (i : I) (L : Finset V) :
    avoidsEdges H (L \ (L ∩ f i)) := by
  intro x hx y hy he
  obtain ⟨z,hz,hz'⟩ := touches.mp (ho i).2.2 _ he
  rcases mem_insert.mp hz with rfl|hz
  · exact (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,hz'⟩)
  exact (mem_sdiff.mp hy).2 (mem_inter.mpr ⟨(mem_sdiff.mp hy).1,(mem_singleton.mp hz) ▸ hz'⟩)

theorem Failure.trace_shortfall (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J) :
    3 < ∑ v ∈ living W f J ∩ f i, (1-w v) := by
  have ht := a.projection_price hw hr hc ho (trace_outside ho i _)
  have hh : (m:ℝ) + 4 ≤ ((living W f J ∩ f i).card:ℝ) := by exact_mod_cast ht
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  change 3 < _ - mass w (living W f J ∩ f i)
  rw [active_left ho hi]
  linarith only [a.cap,hh]

theorem trace_small_cover (hw : ∀ v, 0 < w v) (hr : ranked H W 2)
    (hc : Costly H w T) (hs : S.card ≤ 7) (hd : avoidsEdges H (W \ S)) :
    (optimumCovers H W w T).card ≤ 2^⌊T⌋₊ := by
  let J := optimumCovers H W w T
  have ho (i : ↥J) : Pure H W w T i.val := mem_optimumCovers.mp i.property
  suffices h : (univ : Finset ↥J).card ≤ 2^⌊T⌋₊ by simpa [J] using h
  refine trace_bound hw hr hc Subtype.val_injective ho fun _ P _ a => ?_
  have hu : living W Subtype.val P \ S ⊆ W \ S :=
    sdiff_subset_sdiff (filter_subset _ _) Subset.rfl
  have h₁ := a.projection_price hw hr hc ho (S:=S)
    (fun x hx y hy => hd x (hu hx) y (hu hy))
  have h₂ := a.four_le hw hr hc ho
  omega

theorem trace_light_budget (hw : ∀ v, 0 < w v) (hr : ranked H W 2)
    (hc : Costly H w T)
    (hs : ∀ A, Pure H W w T A → ∑ v ∈ A, max (1-w v) 0 ≤ 3) :
    (optimumCovers H W w T).card ≤ 2^⌊T⌋₊ := by
  let J := optimumCovers H W w T
  have ho (i : ↥J) : Pure H W w T i.val := mem_optimumCovers.mp i.property
  suffices h : (univ : Finset ↥J).card ≤ 2^⌊T⌋₊ by simpa [J] using h
  refine trace_bound hw hr hc Subtype.val_injective ho fun _ P _ a => ?_
  obtain ⟨i,hi⟩ := card_pos.mp (lt_trans (by positivity) a.size)
  have hh := a.trace_shortfall hw hr hc ho hi
  refine False.elim (hh.not_ge (le_trans ?_ (hs _ (ho i))))
  exact le_trans (sum_le_sum (fun _ _ => le_max_left _ _))
    (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => le_max_right _ _))

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
