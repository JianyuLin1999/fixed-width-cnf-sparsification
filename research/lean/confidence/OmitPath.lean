import OmitValenceLink
import OmitHigh
import SplitCapBalance

/-!
# Nested restrictions determined by traces outside chosen covers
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

/-- Each restriction fixes the memberships outside a cover in the current family.
Different parts of the resulting partition may use different covers next. -/
def TracePath (W : Finset V) (f : I → Finset V) (J : Finset I) :
    ℕ → Finset I → Prop
  | 0, P => P = J
  | r + 1, P => ∃ Q, TracePath W f J r Q ∧ P ⊆ Q ∧ ∃ i ∈ Q, living W f P ⊆ f i

theorem TracePath.sub (hp : TracePath W f J r P) : P ⊆ J := by
  induction r generalizing P with
  | zero => rw [TracePath] at hp; exact hp.subset
  | succ r ih =>
    rw [TracePath] at hp
    obtain ⟨Q,hq,hs,_⟩ := hp
    exact hs.trans (ih hq)

theorem live_unit (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hv : v₀ ∈ living W f J) :
    1 ≤ deg H (living W f J) w v₀ := by
  obtain ⟨i,hi,hn⟩ := (mem_filter.mp hv).2.some_out
  have he : v₀ ∈ f i := by
    by_contra h
    exact hn (mem_omissions.mpr ⟨hi,h⟩)
  exact (omitted_neighbors_unit hw hr hc ho hv hi he).trans (vol_mono hw sdiff_subset)

theorem trace_payment (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hs : P ⊆ Q) (hi : i ∈ Q)
    (ha : living W f P ⊆ f i) (hv : v₀ ∈ living W f P) :
    1 ≤ deg H (living W f Q \ living W f P) w v₀ := by
  refine (omitted_neighbors_unit hw hr hc ho (living_sub hs hv) hi (ha hv)).trans
    (vol_mono hw ?_)
  intro u hu
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
  obtain ⟨hl,he⟩ := adj_mem.mp hu
  exact adj_mem.mpr ⟨mem_sdiff.mpr ⟨hl,fun h => hn (ha h)⟩,he⟩

theorem TracePath.degree (hp : TracePath W f J r P)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hv : v₀ ∈ living W f P) :
    r + deg H (living W f P) w v₀ ≤ deg H (living W f J) w v₀ := by
  induction r generalizing P with
  | zero => rw [TracePath] at hp; simp [hp]
  | succ r ih =>
    rw [TracePath] at hp
    obtain ⟨Q,hq,hs,i,hi,ha⟩ := hp
    have h := ih hq (living_sub hs hv)
    have he := degree_split (living_sub hs (W:=W) (f:=f)) H w v₀
    push_cast
    linarith only [h,he,trace_payment hw hr hc ho hs hi ha hv]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
