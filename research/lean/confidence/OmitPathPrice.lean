import OmitPath

/-!
# Frequency and cost of successive trace restrictions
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

theorem Failure.trace_freq (a : Failure W w f T J m) (hp : TracePath W f J r P)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hv : v₀ ∈ living W f P) :
    2 * freq f J v₀ < 1 / (2:ℝ)^r := by
  have hs := living_sub hp.sub hv
  have hq := (mem_filter.mp hs).2
  have he : ((r+1:ℕ):ℝ) ≤ extra W w f J (omissions f J v₀) := by
    rw [Nat.cast_succ]
    exact (add_le_add le_rfl (live_unit hw hr hc ho hv)).trans
      ((hp.degree hw hr hc ho hv).trans (row_degree_le ho hw hs))
  have h := a.prior (Nat.succ_pos r) hq.sub.1 hq.ne
    (by simpa using left_drop (T:=T) hq he)
  have hv' : (2:ℝ)^(r+1) * (omissions f J v₀).card < J.card := by exact_mod_cast h
  rw [freq,←mul_div_assoc,div_lt_div_iff₀ a.labels (by positivity),one_mul]
  rw [pow_succ] at hv'
  linarith only [hv']

theorem Failure.trace_charge (a : Failure W w f T J m) (hp : TracePath W f J r P)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hs : A ⊆ living W f P) (hl : c ≤ mass w A) :
    c * (1 - 1 / (2:ℝ)^r) ≤ skewMass w f J A := by
  have he : 1 ≤ (2:ℝ)^r := one_le_pow₀ (by norm_num)
  refine (mul_le_mul_of_nonneg_right hl
    (sub_nonneg.mpr ((div_le_one (by positivity)).mpr he))).trans ?_
  rw [skewMass,mass,sum_mul]
  exact sum_le_sum fun v hv => mul_le_mul_of_nonneg_left
    (sub_le_sub_left (a.trace_freq hp hw hr hc ho (hs hv)).le _) (hw v).le

theorem live_two (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hn : (living W f P).Nonempty) :
    2 ≤ mass w (living W f P) := by
  obtain ⟨u,hu⟩ := hn
  obtain ⟨i,hi,h⟩ := (mem_filter.mp hu).2.some_out
  have ht : u ∈ f i := by
    by_contra he
    exact h (mem_omissions.mpr ⟨hi,he⟩)
  have ha : 1 ≤ mass w (living W f P \ f i) :=
    (omitted_neighbors_unit hw hr hc ho hu hi ht).trans
      (vol_mono hw (sdiff_subset_sdiff_left _ (adj_sub _ _ _)))
  obtain ⟨v,hv⟩ : (living W f P \ f i).Nonempty := by
    by_contra! he
    rw [he,mass,sum_empty] at ha
    norm_num at ha
  have hb : 1 ≤ mass w (living W f P \ (living W f P \ f i)) := by
    refine (live_unit hw hr hc ho (mem_sdiff.mp hv).1).trans (vol_mono hw ?_)
    intro x hx
    obtain ⟨hs,he⟩ := adj_mem.mp hx
    obtain ⟨y,hy,hy'⟩ := touches.mp (ho i).2.2 _ he
    rcases mem_insert.mp hy with rfl|hy
    · exact False.elim ((mem_sdiff.mp hv).2 hy')
    exact mem_sdiff.mpr ⟨hs,fun h => (mem_sdiff.mp h).2 ((mem_singleton.mp hy) ▸ hy')⟩
  unfold mass at *
  rw [sum_sdiff_eq_sub sdiff_subset] at hb
  linarith only [ha,hb]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
