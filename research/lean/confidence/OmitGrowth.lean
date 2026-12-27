import OmitUnit
import OmitStar

/-!
# Branch depth forces large ordinary degree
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

theorem Failure.trace_neighbors (a : Failure W w f T J m) (hp : TracePath W f J r P)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hv : v₀ ∈ living W f P) :
    (adj H (living W f P) v₀).card + 2^r + r ≤ (adj H (living W f J) v₀).card + 1 := by
  induction r generalizing P with
  | zero => rw [TracePath] at hp; simp [hp]
  | succ r ih =>
    rw [TracePath] at hp
    obtain ⟨Q,hq,hs,i,hi,ha⟩ := hp
    have h := ih hq (living_sub hs hv)
    have ht := a.trace_unit hq hw hr hc ho ((adj_sub _ _ _).trans sdiff_subset)
      (trace_payment hw hr hc ho hs hi ha hv)
    have he : adj H (living W f Q \ living W f P) v₀ =
        adj H (living W f Q) v₀ \ adj H (living W f P) v₀ := by
      ext u
      simp only [adj_mem,mem_sdiff]
      tauto
    rw [he,card_sdiff_of_subset (adj_up (living_sub hs) H v₀)] at ht
    have hm := card_le_card (adj_up (living_sub hs (W:=W) (f:=f)) H v₀)
    rw [pow_succ]
    omega

theorem Failure.trace_growth (a : Failure W w f T J m) (hp : TracePath W f J r P)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hv : v₀ ∈ living W f P) :
    2^r + 1 ≤ (adj H (living W f P) v₀).card ∧
      2^(r+1) + r ≤ (adj H (living W f J) v₀).card := by
  have h := a.trace_unit hp hw hr hc ho (adj_sub H _ v₀) (live_unit hw hr hc ho hv)
  have he := a.trace_neighbors hp hw hr hc ho hv
  rw [pow_succ]
  omega

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
