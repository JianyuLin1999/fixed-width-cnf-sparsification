import SplitFiniteCore

/-!
# The simultaneous projection preserves the unit condition
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T d : ℝ}
variable {k m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j l : I}

/-- A positive witness for an active point cannot lie in a removed pool. -/
theorem Family.witness_survives (h : Family W w f T) (p : Match f J P Q)
    (hx : extra W w f J P = 1) (hi : i ∈ J) {v u : V}
    (hw : v ∈ W) (hv : v ∉ core W f Q)
    (hu : u ∈ core W f (omissions f J v) \ f i) (hp : 0 < w u) :
    u ∉ core W f P := by
  have hn : ¬ ∀ j ∈ Q, v ∈ f j := fun hh => hv (mem_core.mpr ⟨hw,hh⟩)
  push Not at hn
  obtain ⟨j,hj,hv'⟩ := hn
  have hh := p.second.sub.1 hj
  have hjo : j ∈ omissions f J v := mem_omissions.mpr ⟨hh,hv'⟩
  obtain ⟨hu,hu'⟩ := mem_sdiff.mp hu
  intro he
  have hb : u ∈ pool W f J P := mem_sdiff.mpr ⟨he,fun h' => hu' (core_in hi h')⟩
  exact h.pool_skip p.first hx hh (fun h' => disjoint_left.mp p.apart h' hj)
    hb hp (core_in hjo hu)

/-- The projected labels are indexed by the original labels. Separation is
used for injectivity only and is not required of the projected family. -/
theorem Family.project_both (h : Family W w f T) (p : Match f J P Q)
    (he : P ∪ Q = J) (hx : extra W w f J P = 1) (hy : extra W w f J Q = 1)
    (hs : Separated w f J) (hf : ∀ i ∈ J, f i ⊆ W) :
    Family W w (residual W f J P Q) (left W w f T J - 1) := by
  refine ⟨h.pos,h.residual_inj hs he hx hy,h.residual_weight p he,?_⟩
  intro L i _ v hv hn
  obtain ⟨hvi,hv'⟩ := mem_sdiff.mp hv
  have hw := hf i.val i.property hvi
  have hsub (j : ↥J) (hj : j ∈ omissions (residual W f J P Q) L v) :
      j.val ∈ omissions f J v :=
    mem_omissions.mpr ⟨j.property,fun hvj =>
      (mem_omissions.mp hj).2 (mem_sdiff.mpr ⟨hvj,hv'⟩)⟩
  obtain ⟨j,hj⟩ := hn
  let A := core W f (omissions f J v) \ f i.val
  have ht : 1 ≤ mass w A := h.unit J i.val i.property v hvi ⟨j.val,hsub j hj⟩
  have hl : mass w (A.filter fun u => 0 < w u) = mass w A := by
    unfold mass
    rw [sum_filter]
    refine sum_congr rfl fun u _ => ?_
    split
    · rfl
    · exact le_antisymm (h.pos _) (le_of_not_gt ‹_›)
  refine (ht.trans hl.ge).trans (h.mono ?_)
  intro u hu
  obtain ⟨hu,hp⟩ := mem_filter.mp hu
  have h₁ := h.witness_survives p hx i.property hw
    (fun hh => hv' (mem_union_right _ hh)) hu hp
  have h₂ := h.witness_survives p.symm hy i.property hw
    (fun hh => hv' (mem_union_left _ hh)) hu hp
  obtain ⟨huc,hui⟩ := mem_sdiff.mp hu
  refine mem_sdiff.mpr ⟨mem_core.mpr ⟨(mem_core.mp huc).1,?_⟩,
    fun hh => hui (mem_sdiff.mp hh).1⟩
  intro k hk
  exact mem_sdiff.mpr ⟨core_in (hsub k hk) huc,
    fun hh => (mem_union.mp hh).elim h₁ h₂⟩

theorem Family.project_bound (h : Family W w f T) (p : Match f J P Q)
    (he : P ∪ Q = J) (hx : extra W w f J P = 1) (hy : extra W w f J Q = 1)
    (hs : Separated w f J) (hf : ∀ i ∈ J, f i ⊆ W) :
    (J.card:ℝ) ≤ (2:ℝ)^(left W w f T J - 1) := by
  have hp := h.project_both p he hx hy hs hf
  have ht : left W w (residual W f J P Q) (left W w f T J - 1) univ ≤
      left W w f T J - 1 := sub_le_self _ (sum_nonneg fun v _ => h.pos v)
  simpa using (hp.binary univ).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) ht)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
