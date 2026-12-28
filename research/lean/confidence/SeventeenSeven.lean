import SeventeenSevenProjection

/-!
# The maximum row cannot have size seven
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S L : Finset I}

open Seven SevenModel
namespace SevenStage
variable {g : Fin 7 → I} {k : I} {p j l : Fin 7}

theorem assemble (a : Failure W w f T J 4) (ho : ∀ i, Pure H W w T (f i))
    (hn : J.card = 17) (hz : left W w f T J < 5) (hu : ∀ R, RowAt f J R → R.card ≤ 7)
    (hq : RowAt f J Q) (he : Q.card = 7) :
    ∃ g, SevenStage H W w f T J Q g := by
  have hs := a.seven ho hn hq he ((left_drop (T:=T) hq (a.cost_seven hn hq he hu)).trans_lt
    (by linarith only [hz]))
  obtain ⟨g,hg⟩ := hs.model ho
  exact ⟨g,a,ho,hn,hz,hu,hq,hs,hg⟩

theorem impossible (s : SevenStage H W w f T J Q g) : False := by
  obtain ⟨P,hP,hd,he,_⟩ := s.opposite_row.2
  obtain ⟨g',t⟩ := assemble s.fail s.pure s.count s.price s.maxRow hP he
  obtain ⟨R,_,_,_,hu⟩ := t.opposite_row.2
  have hr := hu Q s.row hd.symm (by rw [s.seven.size];decide)
  subst R
  obtain ⟨k,hk,hkq,hkp⟩ := s.fail.outside_two s.row hP
  have hk' : k ∈ J \ (Q ∪ P) := mem_sdiff.mpr ⟨hk,fun h => (mem_union.mp h).elim hkq hkp⟩
  have hk'' : k ∈ J \ Q := mem_sdiff.mpr ⟨hk,hkq⟩
  obtain ⟨i,hi,j,hj,hij,hi',hj'⟩ := s.two_axes hP hd (by omega) hk'
  exact s.not_pure hij inter_subset_left inter_subset_left
    (s.pure_lb t hd hu hk' hi hi') (s.pure_lb t hd hu hk' hj hj')
    (s.through_pure hk'' hi') (s.through_pure hk'' hj')

end SevenStage

theorem Failure.exclude_seven (a : Failure W w f T J 4)
    (_hw : ∀ v, 0 < w v) (_hr : ranked H W 2) (_hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hn : J.card = 17) (hz : left W w f T J < 5)
    (hu : ∀ R, RowAt f J R → R.card ≤ 7) (hq : RowAt f J Q) (he : Q.card = 7) :
    False := by
  obtain ⟨g,s⟩ := SevenStage.assemble a ho hn hz hu hq he
  exact s.impossible

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
