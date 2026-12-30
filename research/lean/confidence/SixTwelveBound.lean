import SixObstruction
import SixCorrection
import SixNoFlat
import SixIntersect

/-!
# A sparse side has no equally expensive opposite
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}

namespace Six
variable (a : Six V I)
variable {A B C D E F G H J K L P Q R S U X Y Z : Finset I} {i j k p q : I}

theorem sparse_inside (hm : a.bounded 12) (hp : a.row a.J P) (he : 9 ≤ P.card)
    (hh : a.row P H) (b : a.Thin H) (hnB : B.Nonempty) (hd : Disjoint B H) (hz : a.z H ≤ a.z B)
    (hx : a.row a.J X) (hX : P ∩ X = B) : X = B := by
  by_contra hn
  have hxp : ¬X ⊆ P := fun h => hn ((inter_eq_right.mpr h).symm.trans hX)
  have hd' : Disjoint H X := disjoint_left.mpr fun _ hi hi' =>
    disjoint_left.mp hd (hX ▸ mem_inter.mpr ⟨hh.sub.1 hi,hi'⟩) hi
  have hb : a.row X B := by
    have e := (inter_comm X P).trans hX
    have hu : (X ∩ P).Nonempty := by
      rw [e]
      exact hnB
    exact e ▸ a.trace hp hx.sub.1 hu hxp
  obtain ⟨k,hk,_,hk',ht⟩ := a.avoid_all hm hp he hh (by rw [b.size];decide) hx
  apply b.obstruction k
  intro i hi
  have h := a.joint_lower hx b.sub hd' hk hk' hi (fun R hr _ => ht R hr)
  linarith only [hz,h,a.drop hb,a.split hx.sub.1,a.cap]

theorem sparse_pair (hm : a.bounded 12) (hp : a.row a.J P) (he : P.card = 12)
    (hh : a.row P H) (b : a.Thin H) (hb : a.row P B) (hb' : B.card = 6)
    (hd : Disjoint B H) (hz : a.z H ≤ a.z B) : False := by
  obtain ⟨Q,hq,hdq,hqn⟩ := a.opposite hp (by omega)
  obtain ⟨k,hk,hkp,hkq,ht⟩ := a.avoid_all hm hp (by omega) hh (by rw [b.size];decide) hq
  have h : (H.card:ℝ) + 4 * 1 + 6 * a.u P B ≤ 6 * a.x a.J Q := by
    refine (add_le_add (add_le_add
      (a.demand hq b.sub (hdq.symm.mono_right hh.sub.1))
      (mul_le_mul_of_nonneg_left (a.at_point hq hk hkq) (by norm_num : (0:ℝ) ≤ 4)))
      (le_refl _)).trans ?_
    rw [a.trace_u hp.sub.1 hb,a.pool hq,amt,amt,amt,a.times,a.times,a.times,a.plus,a.plus]
    refine a.less fun R hr => ?_
    by_cases e : P ∩ R = B
    · have er := a.sparse_inside hm hp (by omega) hh b hb.ne hd hz hr e
      subst R
      have d := hdq.symm.mono_right hb.sub.1
      have hn : k ∉ B := fun h => hkp (hb.sub.1 h)
      simp [d,e,hn,disjoint_iff_inter_eq_empty.mp hd.symm]
    by_cases d : Disjoint Q R
    · by_cases hkr : k ∈ R
      · have hc : (H ∩ R).card ≤ 2 := by
          by_cases ht' : (H ∩ R).Nonempty
          · exact b.small _ (a.trace hr b.sub ht' (ht R hr hkr))
          rw [not_nonempty_iff_eq_empty.mp ht',card_empty];decide
        have ht' : ((H ∩ R).card:ℝ) ≤ 2 := by exact_mod_cast hc
        simp [e,d,hkr]
        linarith only [ht']
      have hu : ((H ∩ R).card:ℝ) ≤ 6 := by
        exact_mod_cast (card_le_card (inter_subset_left : H ∩ R ⊆ H)).trans b.size.le
      simp [d,e,hkr,hu]
    simp [e,d]
  rw [b.size] at h
  push_cast at h
  have hy := (a.max_twelve hm hp he).1
  linarith only [h,a.six_heavy (by linarith only [hy]) hb hh hd.symm hb',
    a.pool_lt hq hqn,hy,a.strict b.sub b.size.ge]

/-! ## Exclusion of a maximum of twelve -/

theorem main_six (hm : a.bounded 12) (hp : a.row a.J P) (he : P.card = 12)
    (hh : a.row P H) (hh' : H.card = 6) (hb : a.row P B) (hb' : B.card = 6)
    (hd : Disjoint B H) (hz : a.z H ≤ a.z B) :
    7 ≤ a.β P + a.z P := by
  have hy := (a.max_twelve hm hp he).1
  have h : ¬a.sparse H := fun hs => a.sparse_pair hm hp he hh
    ⟨hh.sub.1.trans hp.sub.1,hh',by linarith only [hy,a.drop hh],hs⟩ hb hb' hd hz
  linarith only [a.rich_six hp.sub.1 hy hh hh' hb hd h,hz]

theorem twelve_bound (hm : a.bounded 12) (hp : a.row a.J P) (he : P.card = 12) :
    7 + a.eights P / 2 ≤ a.β P + a.z P := by
  by_cases ht : ∃ H, a.row P H ∧ H.card = 8
  · obtain ⟨H,hh,he'⟩ := ht
    exact a.weight_eights hp he (a.max_twelve hm hp he).1 hh he'
  push Not at ht
  rw [a.eight_zero ht,zero_div,add_zero]
  obtain ⟨H,hh,hh'⟩ := a.five_trace hp he.ge (by rw [he];exact hm)
  obtain ⟨h₆,hb⟩ := (a.twelve_pairs hm hp he H hh hh').resolve_right (ht _ hh)
  have hc : (P \ H).card = 6 := by rw [card_sdiff_of_subset hh.sub.1,he,h₆]
  rcases le_total (a.z H) (a.z (P \ H)) with h|h
  · exact a.main_six hm hp he hh h₆ hb hc disjoint_sdiff_self_left h
  exact a.main_six hm hp he hb hc hh h₆ disjoint_sdiff_self_right h

theorem no_twelve (hm : a.bounded 12) : a.bounded 11 := by
  apply a.below_twelve hm
  intro P hp he
  have ht := a.twelve_bound hm hp he
  have hn : 0 ≤ a.eights P := a.nn _ _
  exact ⟨a.twelve_pairs hm hp he,by linarith only [ht,hn],fun _ => ht⟩

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
