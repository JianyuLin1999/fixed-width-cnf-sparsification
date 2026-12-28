import QuadBudget

/-!
# Extension and internal weight of coordinate sides
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S : Finset I} {p k l : I}
variable {K D E : Finset (Finset I)} {i j r : I} {v₀ : V}
variable {n : ℕ} {u₀ : V}

/-- A face system in an ambient family. Only the side prices, two
price bounds and the mass of strictly internal copies are used. -/
structure CubeTest (W : Finset V) (w : V → ℝ) (f : I → Finset V) (T : ℝ)
    (J Q : Finset I) (K : Finset (Finset I)) (n : ℕ) : Prop extends FaceRows f Q K n where
  fam : Family W w f T
  row : RowAt f J Q
  low : left W w f T Q < (n:ℝ) + 1/2
  cap : left W w f T J < (n:ℝ) + 2
  side : ∀ A ∈ K, (n:ℝ) ≤ left W w f T A + 1
  short : mass w ((living W f J).filter fun v => omissions f J v ⊂ Q) < 1

namespace CubeTest

variable (d : CubeTest W w f T J Q K n)
include d

theorem internal (he : P ∈ K)
    (hl : l ∈ J \ Q) (ht : through W f Q P l)
    (hv : u₀ ∈ living W f Q) (hu : omissions f Q u₀ = P) (hw : u₀ ∈ f l) :
    u₀ ∈ octShort W f J Q P := by
  have hq := d.row
  refine mem_filter.mpr ⟨hv,hu,?_⟩
  by_contra hs
  obtain ⟨k,hk,hk'⟩ := not_subset.mp hs
  have hr := (mem_filter.mp (living_sub hq.sub.1 hv)).2
  have hp : RowAt f Q P := hu ▸ (mem_filter.mp hv).2
  obtain ⟨i,hi,hi'⟩ := hp.some_out
  have h₁ := d.fam.outside_charge hq (mem_sdiff.mpr ⟨hr.sub.1 hk,hk'⟩) hl hr hk
    (fun h => (mem_omissions.mp h).2 hw) ((omissions_inside hq.sub.1 u₀).symm.trans hu)
  have h₂ : 1 ≤ mass w (pool W f Q P ∩ f l) :=
    (d.fam.blocked ht (mem_sdiff.mpr ⟨hi,hi'⟩)).trans (d.fam.mono sdiff_subset)
  have h₃ : mass w (pool W f Q P \ f l) + mass w (pool W f Q P ∩ f l) = extra W w f Q P := by
    rw [mass,mass,←sum_union (disjoint_sdiff_self_right.symm.mono_right inter_subset_right),
      sdiff_union_inter]
    rfl
  linarith only [d.cap,h₁,h₂,h₃,d.side P he,
    left_drop (W:=W) (T:=T) (w:=w) hq (le_refl _),
    left_drop (W:=W) (T:=T) (w:=w) hp (le_refl _)]

theorem heavy (hp : P ∈ K)
    (hu : (∀ j ∈ J \ Q, ¬ through W f Q P j) ∨
      ∃ l ∈ J \ Q, through W f Q P l ∧ through W f Q (Q \ P) l) :
    1/2 < mass w (octShort W f J Q P) := by
  obtain ⟨i,hi⟩ := (d.rows P hp).ne
  have hiq := d.halves P hp hi
  let U := (living W f Q).filter fun v => i ∈ omissions f Q v ∧ omissions f Q v ∉ K
  have h₀ := d.rows _ (d.closed P hp)
  have h₁ : i ∈ Q \ (Q \ P) := mem_sdiff.mpr ⟨hiq,fun h => (mem_sdiff.mp h).2 hi⟩
  have aux (v) (hv : v ∈ pool W f Q (Q \ P)) (hv' : v ∉ f i)
      (h : v ∈ living W f Q → omissions f Q v = P → v ∈ octShort W f J Q P) :
      v ∈ octShort W f J Q P ∪ U := by
    obtain ⟨hy,hd⟩ := h₀.neighbor hv
    have hc : v ∈ living W f Q := mem_filter.mpr ⟨(mem_core.mp (mem_sdiff.mp hv).1).1,hy⟩
    by_cases ht : omissions f Q v ∈ K
    · have he : omissions f Q v = P := eq_of_subset_of_card_le
        (fun _ t => by_contra fun h' => disjoint_left.mp hd (mem_sdiff.mpr ⟨hy.sub.1 t,h'⟩) t)
        (d.equal _ hp _ ht).le
      exact mem_union_left _ (h hc he)
    exact mem_union_right _ (mem_filter.mpr ⟨hc,mem_omissions.mpr ⟨hiq,hv'⟩,ht⟩)
  have hh : 1 ≤ mass w (octShort W f J Q P ∪ U) := by
    rcases hu with hu|⟨l,hl,ht,ht'⟩
    · have h₂ : 1 ≤ mass w (pool W f Q (Q \ P) \ f i) := by
        rw [pool_charge hiq]
        exact d.fam.charge h₀ hiq (mem_sdiff.mp h₁).2
      refine h₂.trans (d.fam.mono ?_)
      intro v hv
      obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
      refine aux v hv hv' fun hc he => mem_filter.mpr ⟨hc,he,fun j hj => ?_⟩
      obtain ⟨hj,hv⟩ := mem_omissions.mp hj
      exact by_contra fun h => hu j (mem_sdiff.mpr ⟨hj,h⟩) ⟨v,hc,he,hv⟩
    refine (d.fam.blocked ht' h₁).trans (d.fam.mono ?_)
    intro v hv
    obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
    obtain ⟨hv,hw⟩ := mem_inter.mp hv
    exact aux v hv hv' fun hc he => d.internal hp hl ht hc he hw
  have hx : Disjoint (octShort W f J Q P) U := by
    intro S hs ht v hv
    exact False.elim ((mem_filter.mp (ht hv)).2.2 ((mem_filter.mp (hs hv)).2.1.symm ▸ hp))
  rw [mass,sum_union hx] at hh
  change 1 ≤ mass w (octShort W f J Q P) + mass w U at hh
  have ht₁ : mass w U + n ≤ left W w f T Q := d.toFaceRows.small_corner d.fam hiq
  linarith only [ht₁,hh,d.low]

end CubeTest

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
