import QuadInternal

/-!
# An external label misses a vertex of every sufficiently cheap cube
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

namespace CubeTest

variable (d : CubeTest W w f T J Q K n)
include d

theorem unmarked (hl : l ∈ J \ Q) :
    ∃ p ∈ Q, ∀ A ∈ K, p ∈ A → ¬ through W f Q A l := by
  let E := K.filter fun A => through W f Q A l
  have he (A) (ha : A ∈ E) : Q \ A ∉ E := by
    intro h
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    obtain ⟨hb,hb'⟩ := mem_filter.mp h
    have hr := d.rows A ha
    have hne : A ≠ Q \ A := by
      obtain ⟨i,hi⟩ := hr.ne
      exact fun e => (mem_sdiff.mp (e ▸ hi : i ∈ Q \ A)).2 hi
    have hu := d.heavy ha (Or.inr ⟨l,hl,ha',hb'⟩)
    have hv := d.heavy hb (Or.inr ⟨l,hl,hb',by
      rw [Finset.sdiff_sdiff_eq_self hr.sub.1]
      exact ha'⟩)
    linarith only [hu,hv,d.fam.corner_short d.short d.row hne]
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (cubeFace Q E).card by
    rw [(d.face (E:=E) (filter_subset _ _) he).2]
    exact pow_pos (by decide) _)
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  exact ⟨p,hp,fun A ha h t => hp' A (mem_filter.mpr ⟨ha,t⟩) h⟩

theorem missing (hl : l ∈ J \ Q) :
    ∃ p ∈ Q, ∀ R, RowAt f Q R → p ∈ R → ¬ through W f Q R l := by
  obtain ⟨p,hp,hp'⟩ := d.unmarked hl
  refine ⟨p,hp,?_⟩
  intro R hr hpr ht
  have hneR : R ∉ K := fun h => hp' R h hpr ht
  obtain ⟨A,ha,B,hb,hne,ha',hb'⟩ := d.toFaceRows.containers hr hneR
  obtain ⟨D,hd,i,hi,hi'⟩ :
      ∃ D, (D = A ∨ D = B) ∧ ∃ i ∈ J \ Q, through W f Q D i := by
    by_contra! h
    have h₁ := d.heavy ha (Or.inl (h A (Or.inl rfl)))
    have h₂ := d.heavy hb (Or.inl (h B (Or.inr rfl)))
    linarith only [h₁,h₂,d.fam.corner_short d.short d.row hne]
  have hq := d.row
  have hm : D ∈ K ∧ R ⊆ D := by
    rcases hd with rfl|rfl
    · exact ⟨ha,ha'⟩
    exact ⟨hb,hb'⟩
  have hx := d.fam.extend_charge hq hi hl hi' (hp' D hm.1 (hm.2 hpr))
  have hu : mass w (pool W f Q D \ f l) + n ≤ left W w f T Q := by
    refine d.toFaceRows.spare d.fam hp ?_ ?_
    · intro v hv
      obtain ⟨hv,hv'⟩ := mem_sdiff.mp (mem_sdiff.mp hv).1
      exact mem_sdiff.mpr ⟨core_in (hm.2 hpr) hv,hv'⟩
    intro C hc j hj
    by_cases h : j ∈ R
    · have hg := d.rows _ (d.closed _ (mem_filter.mp hc).1)
      refine (d.fam.charge hg hj.mem (fun t => (mem_sdiff.mp t).2 hj.hit)).trans (d.fam.mono ?_)
      intro v hv
      obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr
        ⟨core_in (mem_sdiff.mpr ⟨hp,(mem_filter.mp hc).2⟩) hv,hv'⟩,fun t => ?_⟩
      exact hv' (core_in (hm.2 h) (mem_sdiff.mp (mem_sdiff.mp t).1).1)
    refine (d.fam.blocked ht (mem_sdiff.mpr ⟨hj.mem,h⟩)).trans (d.fam.mono ?_)
    intro v hv
    obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
    obtain ⟨hv,hw⟩ := mem_inter.mp hv
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨core_in hpr (mem_sdiff.mp hv).1,hv'⟩,
      fun t => (mem_sdiff.mp t).2 hw⟩
  linarith only [hu,hx,d.cap,left_drop (W:=W) (w:=w) (T:=T) hq (le_refl _)]

end CubeTest

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
