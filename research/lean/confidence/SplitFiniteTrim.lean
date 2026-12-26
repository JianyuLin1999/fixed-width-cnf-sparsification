import SplitGridCosts

/-!
# Removing zero weights and constant incidences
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

def supportRows (W : Finset V) (w : V → ℝ) (f : I → Finset V) (J : Finset I) :=
  W.filter fun v => 0 < w v ∧ (∃ i ∈ J, v ∈ f i) ∧ ∃ j ∈ J, v ∉ f j

def trimRows (W : Finset V) (w : V → ℝ) (f : I → Finset V) (J : Finset I)
    (i : ↥J) := f i ∩ supportRows W w f J

theorem Family.positive_mass (h : Family W w f T) (S : Finset V) :
    mass w (S.filter fun v => 0 < w v) = mass w S := by
  unfold mass
  rw [sum_filter]
  refine sum_congr rfl fun v _ => ?_
  split
  · rfl
  · exact le_antisymm (h.pos _) (le_of_not_gt ‹_›)

theorem Family.trim_cost (h : Family W w f T) (i : ↥J) :
    mass w (trimRows W w f J i) ≤ left W w f T J := by
  have ht : mass w (f i \ core W f J) + mass w (core W f J) = mass w (f i) :=
    sum_sdiff (core_in i.property)
  refine le_trans (h.mono (U:=trimRows W w f J i) (S:=f i \ core W f J) ?_) ?_
  · intro v hv
    obtain ⟨hvi,hv⟩ := mem_inter.mp hv
    obtain ⟨j,hj,hvj⟩ := (mem_filter.mp hv).2.2.2
    exact mem_sdiff.mpr ⟨hvi,fun he => hvj (core_in hj he)⟩
  unfold left
  linarith [h.weight i]

theorem Family.trim_separated (h : Family W w f T) (hs : Separated w f J)
    (hf : ∀ i ∈ J, f i ⊆ W) : Separated w (trimRows W w f J) univ := by
  intro i _ j _ hne
  have ht := hs _ i.property _ j.property (fun he => hne (Subtype.ext he))
  rw [←h.positive_mass] at ht
  refine ht.trans_le (h.mono ?_)
  intro v hv
  obtain ⟨hv,hp⟩ := mem_filter.mp hv
  obtain ⟨hi,hj⟩ := mem_sdiff.mp hv
  have ha : v ∈ supportRows W w f J := mem_filter.mpr ⟨hf _ i.property hi,hp,
    ⟨_,i.property,hi⟩,_,j.property,hj⟩
  exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hi,ha⟩,fun he => hj (mem_inter.mp he).1⟩

theorem Family.trim (h : Family W w f T) (hs : Separated w f J)
    (hf : ∀ i ∈ J, f i ⊆ W) :
    Family (supportRows W w f J) w (trimRows W w f J) (left W w f T J) := by
  refine ⟨h.pos,?_,h.trim_cost,?_⟩
  · intro i j he
    by_contra hn
    have hh := h.trim_separated hs hf i (mem_univ i) j (mem_univ j) hn
    rw [he,sdiff_self] at hh
    change 1 < mass w (∅ : Finset V) at hh
    rw [mass,sum_empty] at hh
    norm_num at hh
  intro L i _ v hv hn
  obtain ⟨hvi,hv⟩ := mem_inter.mp hv
  have hs' (j : ↥J) (hj : j ∈ omissions (trimRows W w f J) L v) :
      j.val ∈ omissions f J v :=
    mem_omissions.mpr ⟨j.property,fun hvj =>
      (mem_omissions.mp hj).2 (mem_inter.mpr ⟨hvj,hv⟩)⟩
  obtain ⟨j,hj⟩ := hn
  have ht := h.unit J _ i.property v hvi ⟨j.val,hs' j hj⟩
  rw [←h.positive_mass] at ht
  refine ht.trans (h.mono ?_)
  intro u hu
  obtain ⟨hu,hp⟩ := mem_filter.mp hu
  obtain ⟨hu,hui⟩ := mem_sdiff.mp hu
  have ha : u ∈ supportRows W w f J := mem_filter.mpr ⟨(mem_core.mp hu).1,
    hp,⟨_,j.property,core_in (hs' j hj) hu⟩,_,i.property,hui⟩
  refine mem_sdiff.mpr ⟨mem_core.mpr ⟨ha,?_⟩,fun he => hui (mem_inter.mp he).1⟩
  exact fun k hk => mem_inter.mpr ⟨core_in (hs' k hk) hu,ha⟩

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
