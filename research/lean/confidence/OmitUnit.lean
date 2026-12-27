import OmitDepth

/-!
# Exponential growth in the number of neighbors along trace restrictions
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

/-- A set of unit mass is omitted somewhere by more than half the labels. -/
theorem Failure.omit_union (a : Failure W w f T J m) (ha : A ⊆ living W f J)
    (hh : 1 ≤ mass w A) :
    J.card < 2 * (A.biUnion (omissions f J)).card := by
  let Q := A.biUnion (omissions f J)
  have hq : Q ⊆ J := biUnion_subset.mpr fun _ _ => filter_subset _ _
  by_contra! hn
  have hj : 0 < J.card := by exact_mod_cast a.labels
  change 2 * Q.card ≤ J.card at hn
  have he : A ⊆ pool W f J (J \ Q) := by
    intro v hv
    obtain ⟨hw,hl⟩ := living_mem (ha hv)
    refine mem_sdiff.mpr ⟨mem_core.mpr ⟨hw,fun i hi => ?_⟩,hl⟩
    obtain ⟨hi,hni⟩ := mem_sdiff.mp hi
    by_contra ht
    exact hni (mem_biUnion.mpr ⟨v,hv,mem_omissions.mpr ⟨hi,ht⟩⟩)
  have hx : 1 ≤ extra W w f J (J \ Q) := hh.trans (a.fam.mono he)
  have hp : J.card = (J \ Q).card + Q.card := by
    rw [card_sdiff_of_subset hq]
    have := card_le_card hq
    omega
  have hv := a.prior (by decide : 0 < 1) (sdiff_subset (t:=Q))
    (card_pos.mp (by omega)) (by
      unfold left
      push_cast
      linarith only [hx,extra_add (W:=W) (f:=f) (w:=w) (show J \ Q ⊆ J from sdiff_subset)])
  omega

theorem Failure.trace_unit (a : Failure W w f T J m) (hp : TracePath W f J r P)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (ha : A ⊆ living W f P) (hh : 1 ≤ mass w A) :
    2^r + 1 ≤ A.card := by
  have ht := (a.omit_union (ha.trans (living_sub hp.sub)) hh).trans_le
    (Nat.mul_le_mul_left _ card_biUnion_le)
  have h : (J.card:ℝ) < 2 * ∑ v ∈ A, ((omissions f J v).card:ℝ) := by exact_mod_cast ht
  have he : 1 < ∑ v ∈ A, 2 * freq f J v := by
    simp only [freq,←mul_div_assoc,←sum_div,←mul_sum]
    exact (one_lt_div a.labels).mpr h
  have hg := he.trans_le (sum_le_sum (s:=A) fun v hv =>
    (a.trace_freq hp hw hr hc ho (ha hv)).le)
  rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one,one_lt_div (by positivity)] at hg
  exact Nat.succ_le_of_lt (by exact_mod_cast hg)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
