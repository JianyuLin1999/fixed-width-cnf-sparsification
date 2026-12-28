import TraceJoint

/-!
# A small shared purchase forces the entire varying set to be covered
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

/-- Labels buying less than one unit in the purchase of class P. -/
def smallOverlap (W : Finset V) (w : V → ℝ) (f : I → Finset V)
    (J : Finset I) (i : I) (P : Finset I) :=
  J.filter fun k => mass w (purchase W f i P ∩ (f k \ f i)) < 1

theorem smallOverlap_own (W : Finset V) (w : V → ℝ) (f : I → Finset V)
    (hi : i ∈ J) (P : Finset I) : i ∈ smallOverlap W w f J i P :=
  mem_filter.mpr ⟨hi,by simp [mass]⟩

theorem smallOverlap_pool (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J)
    (hp : P ∈ traceParts W f J i) :
    living W f P ⊆ pool W f J (smallOverlap W w f J i P) := by
  intro x hx
  have hj := living_sub (traceParts_info hp).2.1 hx
  refine mem_sdiff.mpr ⟨mem_core.mpr ⟨(living_mem hj).1,fun k hk => ?_⟩,(living_mem hj).2⟩
  obtain ⟨hk,ht⟩ := mem_filter.mp hk
  obtain ⟨j,hj⟩ := (mem_filter.mp hx).2.ne
  obtain ⟨hj,hn⟩ := mem_omissions.mp hj
  by_contra hb
  rw [purchase_eq ho hi hp hj] at ht
  refine ht.not_ge ((trace_shore hw hr hc ho hi hk
    (mem_sdiff.mpr ⟨traceParts_living hp hx,hb⟩)).trans (vol_mono hw ?_))
  intro y hy
  obtain ⟨hy,he⟩ := adj_mem.mp hy
  refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨?_,(mem_sdiff.mp hy).2⟩,hy⟩
  obtain ⟨v,hv,hv'⟩ := touches.mp (ho j).2.2 _ he
  rcases mem_insert.mp hv with rfl|hv
  · exact False.elim (hn hv')
  exact (mem_singleton.mp hv) ▸ hv'

theorem Family.overlap_drop (a : Family W w f T) (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J)
    (hp : P ∈ traceParts W f J i) (hb : 1 < P.card) :
    left W w f T (smallOverlap W w f J i P) + left W w f T P + 1 ≤ left W w f T J := by
  have ht : 1 + left W w f T P ≤ extra W w f J (smallOverlap W w f J i P) :=
    (a.joint_mass ho hb).trans (a.mono (smallOverlap_pool hw hr hc ho hi hp))
  unfold left at ht ⊢
  linarith only [ht,extra_add (W:=W) (w:=w) (f:=f)
    (show smallOverlap W w f J i P ⊆ J from filter_subset _ _)]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
