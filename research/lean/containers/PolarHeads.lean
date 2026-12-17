import PolarInstant

/-!
# When each edge admits a blocked point or leaves a legal deletion
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Shadow
variable {X Z : Finset V} {L : Finset V → Finset V → Prop}
variable {u z : Finset V × Finset V}

/-- This condition is imposed on the given edge list, without first discarding supersets. -/
def Exposed (H : Graph V) :=
  ∀ X, Legal H X → ∀ E ∈ H, ∃ v ∈ E, ¬Legal H (insert v X) ∨ Legal H (X ∪ E.erase v)

def choices (H : Graph V) (X : Finset V) (v : V) :=
  H.filter fun E => v ∈ E ∧ (¬Legal H (insert v X) ∨ Legal H (X ∪ E.erase v))

def arms (H : Graph V) (v : V) :=
  (H.filter fun E => v ∈ E).image (fun E => E.erase v)

def ok (H : Graph V) (_ : Finset V) := Legal H

omit [DecidableEq V] in
theorem legal_down (H : Graph V) : Down (ok H) :=
  fun _ _ _ hs h E he hh => h E he (hh.trans hs)

theorem assigned (hh : Exposed H) (hb : Based H W) (hl : Legal H X) :
    Points W H (choices H X) := by
  refine ⟨?_,?_⟩
  · intro E he
    obtain ⟨v,hv,h⟩ := hh X hl E he
    exact ⟨v,(hb E he).2 hv,mem_filter.mpr ⟨he,hv,h⟩⟩
  · intro v _ E h
    exact ⟨(mem_filter.mp h).2.1,(mem_filter.mp h).1⟩

theorem arms_base (hb : Based H W) (v : V) :
    ∀ F ∈ arms H v, F ⊆ W := by
  intro F h
  obtain ⟨E,he,rfl⟩ := mem_image.mp h
  exact (erase_subset ..).trans (hb E (mem_filter.mp he).1).2

theorem arms_end (H : Graph V) (v : V) (X : Finset V) :
    bit (inPlace (arms H v) (ok H) X) ≤ stops H v X := by
  by_cases h : inPlace (arms H v) (ok H) X
  · obtain ⟨F,hF,hs,hl⟩ := h
    obtain ⟨E,he,rfl⟩ := mem_image.mp hF
    have hp : Legal H X ∧ ¬Legal H (insert v X) :=
      ⟨hl,fun h => h E (mem_filter.mp he).1 (fun u hu => mem_insert.mpr
        (or_iff_not_imp_left.mpr fun hv => hs (mem_erase.mpr ⟨hv,hu⟩)))⟩
    rw [stops,bit,bit, if_pos hp]
    split <;> norm_num
  · rw [stops,bit,if_neg h,bit]
    split <;> norm_num

theorem arms_begin (H : Graph V) (v : V) (X R : Finset V) :
    okay H X * fired (choices H X v) (insert v R) ≤
      stops H v X + bit (enter (arms H v) (ok H) X R) := by
  have hn : 0 ≤ bit (enter (arms H v) (ok H) X R) := by unfold bit; split <;> norm_num
  by_cases hl : Legal H X
  · have hs : 0 ≤ stops H v X := by unfold stops bit; split <;> norm_num
    by_cases hy : Legal (choices H X v) (insert v R)
    · simp only [fired,okay,if_pos hy,sub_self,mul_zero]
      exact add_nonneg hs hn
    simp only [fired,okay,if_neg hy,if_pos hl,sub_zero,one_mul]
    by_cases hz : Legal H (insert v X)
    · unfold Legal at hy
      push Not at hy
      obtain ⟨E,he,hx⟩ := hy
      obtain ⟨hm,hv,hb⟩ := mem_filter.mp he
      have hh : enter (arms H v) (ok H) X R :=
        ⟨E.erase v,mem_image.mpr ⟨E,mem_filter.mpr ⟨hm,hv⟩,rfl⟩,fun u hu =>
        (mem_insert.mp (hx (mem_erase.mp hu).2)).resolve_left (mem_erase.mp hu).1,
        hb.resolve_left (not_not.mpr hz)⟩
      rw [bit,if_pos hh]
      linarith
    · rw [stops,bit,if_pos ⟨hl,hz⟩]
      linarith
  · rw [okay,if_neg hl,zero_mul,stops,bit,if_neg (fun h => hl h.1),zero_add]
    exact hn

end Shadow

end
end Flagship.Containers.Routing
