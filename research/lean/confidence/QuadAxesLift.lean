import QuadAxesFrame
import QuadCube

/-!
# Each local three-cube axis is the restriction of a global axis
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

variable {A B C X Y : Finset I}

def quadAll (f : I → Finset V) (Q : Finset I) :=
  Q.powerset.filter fun A => RowAt f Q A ∧ A.card = 8

theorem mem_quadAll : A ∈ quadAll f Q ↔ RowAt f Q A ∧ A.card = 8 := by
  exact mem_filter.trans (and_iff_right_of_imp fun h => mem_powerset.mpr h.1.sub.1)

theorem QuadLow.strict (b : QuadLow W w f T P) (hq : RowAt f P Q) (he : Q.card = 8) :
    mass w ((living W f P).filter fun v => omissions f P v ⊂ Q) < 1 := by
  let a := b.fam
  let S := P \ Q
  have hd : Disjoint Q S := disjoint_sdiff_self_right
  obtain ⟨hs,hc'⟩ := b.opp hq he
  have hv := (b.oct hq he).small
  let D := pool W f P S
  have hsub : (living W f P).filter (fun v => omissions f P v ⊂ Q) ⊆
      D.filter (fun v => omissions f P v ⊂ Q) := by
    intro v hv
    obtain ⟨hv,ht⟩ := mem_filter.mp hv
    obtain ⟨hw,hr⟩ := mem_filter.mp hv
    have h := hs.in_pool (W:=W) hr (hd.symm.mono_right ht.1)
    exact mem_filter.mpr ⟨h (mem_filter.mpr ⟨hw,rfl⟩),ht⟩
  have hh : (Q.card:ℝ) + 4 * mass w (D.filter fun v => omissions f P v ⊂ Q) ≤
      8 * mass w D := by
    refine (add_le_add (a.count hs hq.sub.1 hd.symm) (le_refl _)).trans ?_
    rw [mass,mass,sum_filter,mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun v h => ?_
    have hw := a.pos v
    split
    next ht =>
      have hr := (hs.neighbor h).1
      have hq' : RowAt f Q (omissions f P v) := by
        refine ⟨ht,hr.ne,v,?_⟩
        rw [omissions_inside hq.sub.1,inter_eq_right.mpr ht.1]
      have hc : ((omissions f P v).card:ℝ) ≤ 4 := by exact_mod_cast hv _ hq'
      rw [inter_eq_right.mpr ht.1]
      linarith only [mul_le_mul_of_nonneg_left hc hw]
    next =>
      have hc : ((Q ∩ omissions f P v).card:ℝ) ≤ 8 := by
        exact_mod_cast (card_le_card (show Q ∩ omissions f P v ⊆ Q from inter_subset_left)).trans_eq he
      linarith only [mul_le_mul_of_nonneg_left hc hw]
  rw [he] at hh
  push_cast at hh
  have hl : mass w D < 3/2 := b.cheap hs hc'
  linarith only [hh,hl,a.mono hsub]

theorem QuadLow.lift (a : QuadLow W w f T Q)
    (ha : A ∈ quadAll f Q) (hb : RowAt f A B) (he : B.card = 4) :
    ∃ C ∈ quadAll f Q, A ∩ C = B := by
  obtain ⟨ha,ha'⟩ := mem_quadAll.mp ha
  let b := a.oct ha ha'
  have hh : (A \ B).card = 4 := by rw [card_sdiff_of_subset hb.sub.1,ha',he]
  have hn : B ≠ A \ B := by
    obtain ⟨i,hi⟩ := hb.ne
    exact fun h => (mem_sdiff.mp (h ▸ hi : i ∈ A \ B)).2 hi
  obtain ⟨C,hc,j,hj,v,hv,hc',hj'⟩ := b.corner_extended (a.strict ha ha') ha hb he
    (b.other_half hb he) hh hn
  let R := omissions f Q v
  have hr : RowAt f Q R := (mem_filter.mp (living_sub ha.sub.1 hv)).2
  have ht : A ∩ R = C := (omissions_inside ha.sub.1 v).symm.trans hc'
  have ht' : C.card = 4 := hc.elim (fun h => h ▸ he) (fun h => h ▸ hh)
  have hr' : R.card = 8 := by
    have h : C ⊂ R := by
      refine ⟨ht ▸ inter_subset_right,fun hh => ?_⟩
      have h₁ : j ∈ C := hh (mem_omissions.mpr ⟨(mem_sdiff.mp hj).1,hj'⟩)
      exact (mem_sdiff.mp hj).2 (mem_inter.mp (ht.symm ▸ h₁ : j ∈ A ∩ R)).1
    have := card_lt_card h
    exact (a.small R hr).resolve_left (by omega)
  rcases hc with hc|hc
  · exact ⟨R,mem_quadAll.mpr ⟨hr,hr'⟩,ht.trans hc⟩
  refine ⟨Q \ R,mem_quadAll.mpr (a.opp hr hr'),?_⟩
  rw [← Finset.sdiff_sdiff_eq_self hb.sub.1,←hc,←ht]
  ext i
  simp only [mem_inter,mem_sdiff]
  exact ⟨fun h => ⟨h.1,fun h' => h.2.2 h'.2⟩,
    fun h => ⟨h.1,ha.sub.1 h.1,fun h' => h.2 ⟨h.1,h'⟩⟩⟩

theorem QuadLow.compl (a : QuadLow W w f T Q) (A) (ha : A ∈ quadAll f Q) :
    Q \ A ∈ quadAll f Q := mem_quadAll.mpr (a.opp (mem_quadAll.mp ha).1 (mem_quadAll.mp ha).2)

theorem QuadLow.local_axes (a : QuadLow W w f T Q) (ha : A ∈ quadAll f Q) :
    ∃ D, OctAxes f A D ∧ CubeSix A D := by
  have b := a.oct (mem_quadAll.mp ha).1 (mem_quadAll.mp ha).2
  obtain ⟨D,hd,hh,hc⟩ := b.pairs
  have d : OctAxes f A D := ⟨hd,hh,hc⟩
  exact ⟨D,d,d.cube b a.inside⟩

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
