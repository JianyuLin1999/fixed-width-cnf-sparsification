import OmitPathPrice

/-!
# An absolute depth bound for successive traces in a focused obstruction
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

theorem Failure.path_loss (a : Failure W w f T J m) (hp : TracePath W f J r P)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hn : (living W f P).Nonempty) :
    r - 2 * (1 - 1 / (2:ℝ)^r) + skewMass w f J (living W f P) ≤
      skewMass w f J (living W f J) := by
  induction r generalizing P with
  | zero => rw [TracePath] at hp; simp [hp]
  | succ r ih =>
    rw [TracePath] at hp
    obtain ⟨Q,hq,hs,i,hi,ha⟩ := hp
    have h := ih hq (hn.mono (living_sub hs))
    obtain ⟨v,hv⟩ := hn
    have hg := (trace_payment hw hr hc ho hs hi ha hv).trans
      (vol_mono hw (adj_sub _ _ _))
    have ht := a.trace_charge hq hw hr hc ho sdiff_subset hg
    unfold skewMass at *
    rw [sum_sdiff_eq_sub (living_sub hs)] at ht
    rw [Nat.cast_succ, pow_succ,div_mul_eq_div_div]
    linarith only [h,ht]

theorem Failure.trace_depth (a : Failure W w f T J m) (hp : TracePath W f J r P)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hn : (living W f P).Nonempty) :
    (r:ℝ) ≤ slackWeight W w f T J ∧ r < 12 := by
  have h := a.path_loss hp hw hr hc ho hn
  have hl := a.trace_charge hp hw hr hc ho Subset.rfl (live_two hw hr hc ho hn)
  have hs : skewMass w f J (living W f J) ≤ slackWeight W w f T J := a.cost_balance
  have ht : (r:ℝ) ≤ slackWeight W w f T J := by linarith only [h,hl,hs]
  have hd : (r:ℝ) < 12 := by linarith only [ht,a.below,a.cap]
  exact ⟨ht,by exact_mod_cast hd⟩

theorem TracePath.level_count (hp : TracePath W f J r P)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (hi : Injective f) (ho : ∀ i, Pure H W w T (f i))
    (hd : ∀ v ∈ living W f P, deg H (living W f J) w v ≤ r + 2)
    (ht : left W w f T P < (m:ℝ)+1) : P.card ≤ 2^m := by
  by_contra! he
  obtain ⟨_,_,Q,hq,a,_⟩ := (of_optima hw hr hc hi ho).focus ht he
  obtain ⟨v,hv,hg⟩ := a.high_degree hw hr hc ho
  have hl := living_sub hq hv
  have hw' := monotone_degree hw (living_sub hq (W:=W) (f:=f)) H v
  linarith only [hg,hw',hp.degree hw hr hc ho hl,hd v hl]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
