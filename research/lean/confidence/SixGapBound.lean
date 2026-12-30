import SixUnpaired

/-!
# Weight supported inside a subset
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

theorem confined_mass (_hs : S ⊆ A) :
    a.amt A (fun R => R ⊆ S) ≤ a.x A (A \ S) := by
  rw [a.select]
  unfold x extra
  apply a.fam.mono
  intro v hv
  obtain ⟨hv,hu⟩ := (show v ∈ living a.W a.f A ∧ omissions a.f A v ⊆ S by
    simpa only [mem_filter] using hv)
  obtain ⟨hw,hr⟩ := mem_filter.mp hv
  refine mem_sdiff.mpr ⟨mem_core.mpr ⟨hw,?_⟩,?_⟩
  · intro i hi
    by_contra hn
    exact (mem_sdiff.mp hi).2 (hu (mem_omissions.mpr ⟨(mem_sdiff.mp hi).1,hn⟩))
  obtain ⟨i,hi⟩ := hr.ne
  obtain ⟨hi,hn⟩ := mem_omissions.mp hi
  exact fun h => hn ((mem_core.mp h).2 _ hi)

theorem support_cost (hs : S ⊆ A) :
    a.amt A (fun R => R ⊆ S) + a.z (A \ S) ≤ a.z A := by
  linarith only [a.confined_mass hs,a.split (show A \ S ⊆ A from sdiff_subset)]

namespace Gap
variable {a : Six V I} (b : a.Gap P H B)
include b

theorem light (hf : F ∈ a.fours H) : a.u H F < a.z H - 3 := by
  have d := b.six
  obtain ⟨hr,he⟩ := a.mem_fours.mp hf
  obtain ⟨G,hg,L,hl,hne⟩ := one_lt_card.mp
    (show 1 < ((a.fours H).erase F).card by
      rw [card_erase_of_mem hf]
      have := b.three
      omega)
  obtain ⟨hg',hg⟩ := mem_erase.mp hg
  obtain ⟨hl',hl⟩ := mem_erase.mp hl
  have hgR := (a.mem_fours.mp hg).1
  have hlR := (a.mem_fours.mp hl).1
  have hgF : H \ G ⊆ F := by
    intro i hi
    by_contra h
    exact disjoint_left.mp (d.apart hg hf hg') hi (mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
  have hlF : H \ L ⊆ F := by
    intro i hi
    by_contra h
    exact disjoint_left.mp (d.apart hl hf hl') hi (mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
  have h : a.x H G + a.x H L + a.u H F ≤ a.amt H (fun R => R ⊆ F) := by
    rw [a.pool hgR,a.pool hlR,u,amt,amt,amt,amt,a.plus,a.plus]
    refine a.less fun R hs => ?_
    by_cases e : R = F
    · subst R
      have h₁ : ¬Disjoint G F := fun t => by
        have := card_le_card (a.sdiff_alt hgR hr t.symm)
        rw [d.pair hg,he] at this;omega
      have h₂ : ¬Disjoint L F := fun t => by
        have := card_le_card (a.sdiff_alt hlR hr t.symm)
        rw [d.pair hl,he] at this;omega
      simp [h₁,h₂]
    by_cases h₁ : Disjoint G R
    · have ht := a.sdiff_alt hgR hs h₁.symm
      have h₂ : ¬Disjoint L R := by
        obtain ⟨i,hi⟩ := hs.ne
        exact fun h => disjoint_left.mp (d.apart hg hl hne) (ht hi)
          (a.sdiff_alt hlR hs h.symm hi)
      simp [h₁,h₂,e,ht.trans hgF]
    by_cases h₂ : Disjoint L R
    · simp [h₁,h₂,e,(a.sdiff_alt hlR hs h₂.symm).trans hlF]
    simp [e,h₁,h₂,mark_nn]
  linarith only [h,a.support_cost hr.sub.1,a.one (sdiff_subset.trans d.sub) (d.pair hf).ge,
    a.split hgR.sub.1,a.split hlR.sub.1,a.drop hgR,a.drop hlR]

end Gap

/-! ## Disjoint six-traces cannot leave an exterior point -/

namespace Gap
variable {a : Six V I} (b : a.Gap P H B)
include b

theorem fours_mass : a.amt H (fun S => S.card = 4) ≤ 3 * (a.z H - 3) := by
  have d := b.six
  have h := a.class_cap (a.three_fours d.sub d.price d.size)
    (sub_nonneg.mpr (a.strict d.sub d.size.ge).le) (P:=H)
    (fun _ h => (b.light h).le)
  rw [a.class_sum] at h
  push_cast at h
  refine le_trans ?_ h
  exact a.inc fun S hs he => a.mem_fours.mpr ⟨hs,he⟩

theorem inequality : 2 * (a.z B - 3) < a.z H - 3 := by
  obtain ⟨k,hk,hn⟩ := not_subset.mp b.outside
  rw [mem_union,not_or] at hn
  have h : (H.card:ℝ) + 3 * 1 ≤ 6 * a.x P B + a.amt H (fun S => S.card = 4) := by
    refine (add_le_add (a.demand b.right b.left.sub.1 b.apart)
      (mul_le_mul_of_nonneg_left (a.at_point b.right hk hn.2)
        (by norm_num : (0:ℝ) ≤ 3))).trans ?_
    rw [a.pool b.right,amt,amt,amt,a.lift_bill b.left.sub.1 _ (by simp) (by simp [b.size]),
      a.times,a.times,a.plus,a.plus]
    refine a.less fun R hr => ?_
    by_cases d : Disjoint B R
    · by_cases e : R = H
      · subst R; norm_num [hn.1,d,b.size]
      have hu := a.meet_four (by linarith only [a.small b.host]) b.left hr (Ne.symm e)
      by_cases ht : (H ∩ R).card = 4
      · simp [d,ht]
        linarith only [mark_le (k ∈ R)]
      have t : ((H ∩ R).card:ℝ) ≤ 3 := by
        exact_mod_cast (show (H ∩ R).card ≤ 3 by omega)
      simp [d,ht]
      linarith only [mark_le (k ∈ R),t]
    simp [d,mark_nn]
  rw [b.size] at h
  push_cast at h
  linarith only [h,b.fours_mass,a.split b.right.sub.1,a.small b.host]

theorem not_six : B.card ≠ 6 := by
  intro he
  have d : a.Gap P B H := ⟨b.host,b.right,b.left,he,by rw [b.size];decide,
    b.apart.symm,by rw [union_comm];exact b.outside⟩
  linarith only [d.inequality,b.inequality,a.strict b.six.sub b.size.ge]

end Gap

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
