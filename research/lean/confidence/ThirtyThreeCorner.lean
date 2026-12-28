import ThirtyThreeCornerOutside

/-!
# A missing exterior incidence on each low-cost eight-trace
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S : Finset I} {i j : I} {k : ℕ}
variable {K D : Finset (Finset I)} {l p q r : I} {u₀ : V}

theorem OctAxes.corner_impossible (d : OctAxes f Q K) (b : Octet W w f T Q)
    (c : CubeSix Q K)
    (hn : mass w ((living W f J).filter fun v => omissions f J v ⊂ Q) < 1) (hz : left W w f T J < 5) (hq : RowAt f J Q)
    (hl : l ∈ J \ Q) (hp : p ∈ Q)
    (hp' : ∀ A ∈ K, p ∈ A → ¬ through W f Q A l)
    (hr : RowAt f Q R) (hpr : p ∈ R) (ht : through W f Q R l) : False := by
  have h₄ : R.card ≠ 4 := fun h => hp' R (d.four b hr h) hpr ht
  have h₂ : R.card ≤ 2 := by
    have := b.no_three hr
    have := b.small _ hr
    omega
  obtain ⟨A,ha,B,hb,hne,ha',hb'⟩ := d.containers b c hr h₂
  obtain ⟨D,hd,i,hi,hi'⟩ := b.corner_extended hn hq (d.half A ha).1 (d.half A ha).2
    (d.half B hb).1 (d.half B hb).2 hne
  have hm : D ∈ K ∧ R ⊆ D := by
    rcases hd with rfl|rfl
    · exact ⟨ha,ha'⟩
    exact ⟨hb,hb'⟩
  have hx := b.fam.extend_charge hq hi hl hi' (hp' D hm.1 (hm.2 hpr))
  have hu : mass w (pool W f Q D \ f l) + 3 ≤ left W w f T Q := by
    refine d.spare b c hp ?_ ?_
    · intro v hv
      obtain ⟨hv,hv'⟩ := mem_sdiff.mp (mem_sdiff.mp hv).1
      exact mem_sdiff.mpr ⟨core_in (hm.2 hpr) hv,hv'⟩
    intro C hc j hj
    by_cases h : j ∈ R
    · have hg := (d.half _ (d.opp _ (mem_filter.mp hc).1)).1
      refine (b.fam.charge hg hj.mem (fun t => (mem_sdiff.mp t).2 hj.hit)).trans (b.fam.mono ?_)
      intro v hv
      obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr
        ⟨core_in (mem_sdiff.mpr ⟨hp,(mem_filter.mp hc).2⟩) hv,hv'⟩,fun t => ?_⟩
      exact hv' (core_in (hm.2 h) (mem_sdiff.mp (mem_sdiff.mp t).1).1)
    refine (b.fam.blocked ht (mem_sdiff.mpr ⟨hj.mem,h⟩)).trans (b.fam.mono ?_)
    intro v hv
    obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
    obtain ⟨hv,hw⟩ := mem_inter.mp hv
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨core_in hpr (mem_sdiff.mp hv).1,hv'⟩,
      fun t => (mem_sdiff.mp t).2 hw⟩
  linarith only [hu,hx,hz,left_drop (W:=W) (w:=w) (T:=T) hq (le_refl _)]

/-- An exterior label cannot occur at all eight corners when the
strictly internal classes together weigh less than one. -/
theorem Family.thirty_corner (a : Family W w f T) (ho : ∀ i, Pure H W w T (f i))
    (hs : Separated w f P) (hz : left W w f T P < 9/2)
    (hq : RowAt f P Q) (he : Q.card = 8) (hm : ∀ R, RowAt f Q R → R.card ≤ 4)
    (hu : mass w ((living W f P).filter fun v => omissions f P v ⊂ Q) < 1)
    (hl : l ∈ P \ Q) (ht : ∀ p ∈ Q, ∃ R, RowAt f Q R ∧ p ∈ R ∧ through W f Q R l) :
    False := by
  have hz' : left W w f T P < 5 := by linarith only [hz]
  have hq' : left W w f T Q < 7/2 := by linarith only [hz,a.price_drop hq]
  have b : Octet W w f T Q := ⟨a,he,hq',hm,fun _ hr h =>
    a.three_strict ho (hs.sub (hr.trans hq.sub.1)) h,hs.sub hq.sub.1⟩
  obtain ⟨K,hk,hh,hc⟩ := b.pairs
  have d : OctAxes f Q K := ⟨hk,hh,hc⟩
  have c := d.cube b (fun i => (ho i).1)
  obtain ⟨p,hp,hp'⟩ := d.corner_unmarked b c hu hz' hq hl
  obtain ⟨R,hr,hpr,hr'⟩ := ht p hp
  exact d.corner_impossible b c hu hz' hq hl hp hp' hr hpr hr'

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
