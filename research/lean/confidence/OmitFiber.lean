import OmitBudget
import SplitCurved

/-!
# Uniform bounds on the size of each trace class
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

theorem Failure.trace_cap (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J)
    (hp : P ⊆ J) (ha : living W f P ⊆ f i) :
    left W w f T P < 12 ∧ P.card < 3200 := by
  have hl := a.trace_budget hw hr hc ho hi hp ha
  have ht : left W w f T P < 12 := by linarith only [hl,a.below,a.cap]
  let s := max 0 (left W w f T P - 11)
  have hs : s < 1 := max_lt (by norm_num) (by linarith only [ht])
  have he : left W w f T P ≤ ((11:ℕ):ℝ) + s := by
    have : left W w f T P - 11 ≤ s := le_max_right _ _
    push_cast
    linarith only [this]
  have hh := a.fam.curved P (le_max_left _ _) hs he
  have hh' : curve s < 25 / 16 := max_lt (by linarith only [hs]) (by linarith only [hs])
  have hc' : (P.card:ℝ) < 3200 := by linarith only [hh,hh']
  exact ⟨ht,by exact_mod_cast hc'⟩

/-- At a least failing level the comparison at level eleven suffices
for every part when m > 11. Below it the ordinary one-unit drop suffices. -/
theorem Failure.trace_minimal (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J)
    (hp : P ⊆ J) (ha : living W f P ⊆ f i)
    (hl : ∀ k : ℕ, k < m → ∀ Q ⊆ J, left W w f T Q < (k:ℝ)+1 → Q.card ≤ 2^k) :
    P.card ≤ 2048 := by
  by_cases h : 11 < m
  · have hh := (a.trace_cap hw hr hc ho hi hp ha).1
    exact hl 11 h P hp (by push_cast; linarith only [hh])
  have hd : m ≤ 11 := by omega
  have hs : 0 ≤ slackWeight W w f T J := by
    have he : 0 ≤ skewMass w f J (living W f J) := sum_nonneg fun v hv => a.balanced hv
    exact he.trans a.cost_balance
  have hj : left W w f T J - 1 ≥ slackWeight W w f T J := by
    obtain ⟨v,hv,_⟩ := a.above_quarter
    have hu : 1 ≤ mass w (living W f J \ f i) := by
      by_cases he : v ∈ f i
      · exact (omitted_neighbors_unit hw hr hc ho hv hi he).trans
          (vol_mono hw (sdiff_subset_sdiff_left _ (adj_sub H _ _)))
      obtain ⟨u,hu⟩ : (adj H (living W f J) v).Nonempty := by
        by_contra! hh
        have he' := live_unit hw hr hc ho hv
        rw [deg,hh,sum_empty] at he'
        norm_num at he'
      obtain ⟨hu,he'⟩ := adj_mem.mp hu
      obtain ⟨x,hx,hx'⟩ := touches.mp (ho i).2.2 _ he'
      rcases mem_insert.mp hx with rfl|hx
      · exact False.elim (he hx')
      exact (omitted_neighbors_unit hw hr hc ho hu hi ((mem_singleton.mp hx) ▸ hx')).trans
        (vol_mono hw (sdiff_subset_sdiff_left _ (adj_sub H _ _)))
    have hv' : mass w (living W f J \ f i) + mass w (living W f J ∩ f i) =
        mass w (living W f J) := by
      unfold mass
      rw [←sum_union (disjoint_sdiff_self_right.symm.mono_right inter_subset_right),
        sdiff_union_inter]
    have he : f i \ core W f J ⊆ living W f J ∩ f i := by
      intro u h
      obtain ⟨h,h'⟩ := mem_sdiff.mp h
      have hn : ¬ ∀ k ∈ J, u ∈ f k := fun hh => h' (mem_core.mpr ⟨(ho i).1 h,hh⟩)
      push Not at hn
      obtain ⟨k,hk,hn⟩ := hn
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨(ho i).1 h,⟨filter_subset _ _,
        fun h₁ => (mem_omissions.mp (h₁ hi)).2 h⟩,⟨k,mem_omissions.mpr ⟨hk,hn⟩⟩,u,rfl⟩,h⟩
    have hb : left W w f T J ≤ mass w (living W f J ∩ f i) := by
      refine le_trans (le_of_eq ?_) (a.fam.mono he)
      rw [left,mass,mass,sum_sdiff_eq_sub (core_in hi),(ho i).2.1]
    unfold slackWeight
    linarith only [hu,hv',hb]
  have ht := a.trace_budget hw hr hc ho hi hp ha
  have hn : 0 < m := by
    have : (0:ℝ) < m := by linarith only [hs,hj,a.cap]
    exact_mod_cast this
  have hh := hl (m-1) (by omega) P hp (by
    rw [Nat.cast_sub hn,Nat.cast_one]
    linarith only [ht,hj,a.cap])
  exact hh.trans (show 2^(m-1) ≤ 2^11 from Nat.pow_le_pow_right (by decide) (by omega))

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
